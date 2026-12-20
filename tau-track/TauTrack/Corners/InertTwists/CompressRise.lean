/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.OddRecord

/-!
# Transporting a jump to a smaller support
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


/-- Transfer the entire excess over a local bound to an earlier
opposite-sign subset. Both the bound and the new prime are explicit. -/
theorem compress_rise (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {w s : Finset P} {δ : ℤ} (fw : AtSign w δ) (fs : AtSign s (-δ)) (hs : s ⊆ w)
    (es : ordExp p (κ s) = k+1) (hk : k ≤ b) (hx : BoundedAt b w (κ w))
    (avoid : Finset P) :
    ∃ r ∉ w ∪ avoid, ordExp p (κ s) + (ordExp p (κ w) - (b+1)) ≤
      ordExp p (κ (insert r s)) := by
  obtain ⟨r,hr,hrw,hrs⟩ := rise_prime pts h2 hρ hB fw fs avoid
  have hr' : r ∉ w := fun h => hr (Finset.mem_union_left _ h)
  have hsr : r ∉ s := fun h => hr' (hs h)
  refine ⟨r,hr,?_⟩
  have hle := hrs.symm.le.trans (grow_singular pts h2 hρ hsr).1
  by_contra! h
  let d := b-k
  let x := p^d • κ w
  let c := ordExp p (κ w) - d - 1
  have he : ordExp p x = c+1 := by
    unfold x
    rw [ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _)]
    unfold c d
    omega
  have ex : ordExp p (locAtPow W p (m+1) r.1 x) = c+1 := by
    unfold x at he ⊢
    rw [map_nsmul,ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _),hrw]
    rwa [ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _)] at he
  have bx : BoundedAt k w x := by
    intro i hi
    unfold x
    rw [map_nsmul,← mul_smul,← pow_add,show k+1+d=b+1 by unfold d; omega]
    exact hx i hi
  have ay : AwayAt (insert r w) (κ (insert r s)) := by
    simpa only [one_smul] using (ring_away pts h2 hρ hv (insert r s)).mono
      (Finset.insert_subset_insert r hs) 1
  obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  have fd : δ*δ = 1 := by rcases fw with ⟨-,rfl⟩ | ⟨-,rfl⟩ <;> decide
  have fy : AtSign (insert r s) δ := by simpa using fs.insert hsr
  have fx : galoisConj ℚ K σ W (p^(m+1)) g x = δ • x := by
    unfold x
    rw [map_nsmul,signed_derivative pts h2 hρ hg fw,smul_comm]
  have hy : ordExp p (κ (insert r s)) ≤ c := by unfold c d; omega
  obtain ⟨i,-,-,hiy⟩ := rise_local hK h2 hρ hg (local_order_le r.1 ex) hr'
    (good _ r.2) fd he.le (hy.trans (Nat.le_succ _)) fx (signed_derivative pts h2 hρ hg fy)
    ((ring_away pts h2 hρ hv w).mono (Finset.Subset.refl _) (p^d)) ay bx ex
    ((grow_singular pts h2 hρ hsr).2 k (hrs.trans es))
  exact Nat.not_succ_le_self c (hiy.trans ((local_le_global i _).trans hy))

end TauTrack.Corners.InertTwists
