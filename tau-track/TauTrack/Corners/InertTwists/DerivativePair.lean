/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.KernelSplit
public import TauTrack.Corners.InertTwists.EvenGrowth
public import TauTrack.Corners.InertTwists.LowerBranches
public import TauTrack.Corners.InertTwists.BranchDescent

/-!
# One pair inside an arbitrary earlier localization kernel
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

omit [IsGalois ℚ K] [IsTotallyComplex K] [W.IsElliptic] in
theorem local_order_le (r : KolyvaginPlacePow K W p (m+1)) {x : UpperH K W p m}
    (ho : ordExp p (locAtPow W p (m+1) r x) = b+1) : b ≤ m :=
  Nat.succ_le_succ_iff.mp
    (ho.symm.le.trans (ordExp_le_zmod (p := p) (N := m+1) (locAtPow W p (m+1) r x)))

theorem ring_away (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (s : Finset P) : AwayAt s (κ s) :=
  deepHeegnerSystem_isSelmerAway hK hd h2 (show 1 ≤ m+1 from Nat.succ_pos m) hρ hv pts s

omit [IsTotallyComplex K] [IsGalois ℚ K] [W.IsElliptic] in
private theorem count_local {s : Finset P} {r ℓ : P}
    {x y : W.selmerGroup (placeEmb (K := ℚ)) (p^m)} {d : ℕ}
    (hx : ∀ t ∈ insert ℓ s, localMap σ t x = 0)
    (hy : ∀ t ∈ insert r s, localMap σ t y = 0)
    (ex : addOrderOf (localMap σ r x) = p^d)
    (ey : addOrderOf (localMap σ ℓ y) = p^d) :
    p^(2*d) * kernelSize σ (insert r (insert ℓ s)) ∣ kernelSize σ s :=
  kernel_pair (I := P) (V := fun t : P => LocalH1Pow W p (m+1) t.1) (localMap σ) (s := s) (p := p) (d := d)
    (i := ℓ) (j := r) (x := x) (y := y)
    hx (fun t ht => hy t (Finset.mem_insert_of_mem ht)) ex.symm.dvd ey.symm.dvd

def SplitsPair (σ : K →ₐ[ℚ] SeparableClosure ℚ) (s t : Finset P) (d : ℕ) :=
  SplitsOff (I := P) (L := fun t : P => LocalH1Pow W p (m+1) t.1) (localMap σ) s t (p^d)

theorem derivative_pair
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} (hs : Even s.card) {ℓ r : P} (hl : ℓ ∉ s) (hr : r ∉ insert ℓ s)
    (hk : k < b)
    (hz : ordExp p (locAtPow W p (m+1) r.1 (κ s)) = k+1)
    (ho : ordExp p (locAtPow W p (m+1) r.1 (κ (insert ℓ s))) = b+1)
    (ox : ordExp p (κ (insert ℓ s)) ≤ b+1) (oy : ordExp p (κ (insert r s)) ≤ b+1)
    (hx : BoundedAt k (insert ℓ s) (κ (insert ℓ s)))
    (hy : BoundedAt k (insert r s) (κ (insert r s))) :
    p^(2*(b-k)) * kernelSize σ (insert r (insert ℓ s)) ∣ kernelSize σ s ∧
    (kernelSize σ s = p^(2*(b-k)) * kernelSize σ (insert r (insert ℓ s)) →
      SplitsPair σ s (insert r (insert ℓ s)) (b-k)) := by
  have hb := local_order_le r.1 ho
  obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  have hr' : r ∉ s := fun h => hr (Finset.mem_insert_of_mem h)
  have fx := child_fixed pts h2 hρ hg hs hl
  have fy := child_fixed pts h2 hρ hg hs hr'
  have ax := ring_away pts h2 hρ hv (insert ℓ s)
  have ay := ring_away pts h2 hρ hv (insert r s)
  have hn : p^k • locAtPow W p (m+1) r.1 (κ (insert r s)) ∉ unramifiedAtPow W p (m+1) r.1 := by
    exact (grow_singular pts h2 hρ hr').2 k hz
  have he := second_order hK h2 hρ hg hb hk hl hr (good _ ℓ.2) (good _ r.2)
    ox oy fx fy ax ay hx hy ho hn
  obtain ⟨x,hx',ex,kx⟩ := descend_branch hK h2 hρ hg good fx ax hx hk.le ox (r := r) ho
  obtain ⟨y,hy',ey,ky⟩ := descend_branch hK h2 hρ hg good fy ay hy hk.le oy (r := ℓ) he
  constructor
  · exact count_local (s := s) (ℓ := ℓ) (r := r) (σ := σ) (x := x) (y := y) hx' hy' ex ey

  intro hc
  have : NeZero (p^(b-k)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hf := W.finite_selmerGroup_place (p^m) (placeEmb (K := ℚ))
  rw [mul_comm 2, pow_mul] at hc
  exact kernel_split (I := P) (L := fun t : P => LocalH1Pow W p (m+1) t.1) (localMap σ) (s := s)
    (i := ℓ) (j := r) (x := x) (y := y) hx' hy' ex ey kx ky hc

end TauTrack.Corners.InertTwists
