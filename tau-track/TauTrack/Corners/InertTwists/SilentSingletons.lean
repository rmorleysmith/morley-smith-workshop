/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RelaxedZero
public import TauTrack.Corners.InertTwists.SingularResidue

/-!
# Every singleton vanishes locally on a minimal exceptional rise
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

variable {b k d : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)


theorem fixed_of_unramified (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    (flat : ∀ i : P, ordExp p (κ {i}) ≤ 1)
    {r : P} {x : UpperH K W p m} (ax : AwayAt {r} x)
    (fx : (∀ g : AbsoluteGaloisGroup ℚ, g ∉ σ.fieldRange.fixingSubgroup →
      galoisConj ℚ K σ W (p^(m+1)) g x = x))
    (hx : L r.1 x ∈ unramifiedAtPow W p (m+1) r.1) : x = 0 := by
  apply fixed_zero_of_flat pts h2 hρ hB hv he flat _ fx
  rw [mem_selmerGroup_iff,mem_shafarevichTateGroup_iff]
  intro v
  by_cases h : v = Sum.inl r.1.w
  · subst v
    exact (condition_iff_unramified r.1 (good _ r.2) x).mpr hx
  exact ax v (by simpa using h)

/-- At a prime seeing the bottom, the scaled child spans the
residual fixed classes allowed to be singular only there. -/
theorem child_spans (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    {w : Finset P} (children : ResidualChildren pts h2 hρ w b)
    {r : P} (hr : L r.1 (κ ∅) ≠ 0) {x : UpperH K W p m}
    (ax : AwayAt {r} x) (fx : (∀ g : AbsoluteGaloisGroup ℚ, g ∉ σ.fieldRange.fixingSubgroup →
      galoisConj ℚ K σ W (p^(m+1)) g x = x)) (kx : p • x = 0) :
    ∃ c : ℤ, x = c • (p^b • κ (insert r w)) := by
  have flat := flat_of_children pts h2 hρ hB hv he children
  obtain ⟨-,-,ay,sy,ky,fy⟩ := children r hr
  obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  obtain ⟨c,hc⟩ := local_fixed_residue (hK := hK) h2 r hg (fx g hg) (fy g hg) kx ky sy
  refine ⟨c,sub_eq_zero.mp (fixed_of_unramified pts h2 hρ hB hv he flat ?_ ?_ hc)⟩
  · intro v h
    have h1 := ax v h
    have h2' := ay v h
    unfold toPointH1 at h1 h2' ⊢
    rw [map_sub,map_zsmul,map_sub,map_zsmul,h1,h2',smul_zero,sub_self]
  intro τ ht
  rw [map_sub,map_zsmul,fx τ ht,fy τ ht]

/-- The probing singleton need not be a subsupport of the witness. -/
theorem silent_singletons (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    {w : Finset P} (children : ResidualChildren pts h2 hρ w b) (r : P) (i : P) (hi : i ∈ w) : L i.1 (κ {r}) = 0 := by
  have flat := flat_of_children pts h2 hρ hB hv he children
  have ax := ring_away pts h2 hρ hv {r}
  have fx := fun (g : AbsoluteGaloisGroup ℚ) (hg : g ∉ σ.fieldRange.fixingSubgroup) =>
    odd_fixed (m := m) pts h2 hρ hg (show Odd ({r} : Finset P).card by simp)
  by_cases hr : L r.1 (κ ∅) = 0
  · have hz : L r.1 (κ {r}) = 0 := by
      rw [← ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _),
        (edge_order pts h2 hρ (Finset.mem_singleton_self r)).1,Finset.erase_singleton,hr,
        ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _)]
    rw [fixed_of_unramified pts h2 hρ hB hv he flat ax fx (by rw [hz]; exact Submodule.zero_mem _),
      map_zero]
  have kx : p • κ {r} = 0 := by
    simpa only [pow_one] using (pow_nsmul_eq_zero_iff_ordExp_le
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) (κ {r})) 1).mpr (flat r)
  obtain ⟨c,hc⟩ := child_spans pts h2 hρ hB hv he children hr ax fx kx
  rw [hc,map_zsmul,(children r hr).2.1 i hi,smul_zero]

end TauTrack.Corners.InertTwists
