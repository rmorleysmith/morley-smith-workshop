/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.MissedPeak

/-!
# The intermediate Selmer kernel is a geometric mean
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


/-- Both possible first localizations have the same kernel size. -/
def KernelMidpoint (σ : K →ₐ[ℚ] SeparableClosure ℚ) (s : Finset P) (ℓ r : P) (d : ℕ) : Prop :=
  kernelSize σ s = p^d * kernelSize σ (insert ℓ s) ∧
  kernelSize σ (insert ℓ s) = p^d * kernelSize σ (insert r (insert ℓ s)) ∧
  kernelSize σ (insert r s) = kernelSize σ (insert ℓ s) ∧
  (kernelSize σ (insert ℓ s))^2 = kernelSize σ s * kernelSize σ (insert r (insert ℓ s))

private theorem middle_count {a c e d : ℕ} (h : p^d * c ∣ a) (g : p^d * e ∣ c)
    (he : a = p^(2*d) * e) : c = p^d * e := by
  rw [he,two_mul,pow_add,mul_assoc] at h
  exact Nat.dvd_antisymm ((Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos d)).mp h) g

omit [IsTotallyComplex K] [IsGalois ℚ K] [W.IsElliptic] in
private theorem two_orders {s : Finset P} {ℓ r : P} {d : ℕ}
    {x y : W.selmerGroup (placeEmb (K := ℚ)) (p^m)}
    (hx : ∀ t ∈ insert ℓ s, localMap σ t x = 0)
    (hy : ∀ t ∈ insert r s, localMap σ t y = 0)
    (ex : addOrderOf (localMap σ r x) = p^d)
    (ey : addOrderOf (localMap σ ℓ y) = p^d)
    (he : kernelSize σ s = p^(2*d) * kernelSize σ (insert r (insert ℓ s))) :
    kernelSize σ (insert ℓ s) = p^d * kernelSize σ (insert r (insert ℓ s)) := by
  apply middle_count _ _ he
  · exact kernel_step (I := P) (V := fun t : P => LocalH1Pow W p (m+1) t.1) (localMap σ)
      (x := y) (s := s) (i := ℓ) (fun t ht => hy t (Finset.mem_insert_of_mem ht)) ey.symm.dvd
  · exact kernel_step (I := P) (V := fun t : P => LocalH1Pow W p (m+1) t.1) (localMap σ)
      (x := x) (s := insert ℓ s) (i := r) hx ex.symm.dvd

/-- Retain the intermediate kernels in DerivativePair.derivative_pair.
The two descended witnesses exchange roles when the primes are reversed. -/
theorem derivative_midpoint
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} (hs : Even s.card) {ℓ r : P} (hl : ℓ ∉ s) (hr : r ∉ insert ℓ s)
    (hk : k ≤ b)
    (hz : ordExp p (locAtPow W p (m+1) r.1 (κ s)) = k+1)
    (ho : ordExp p (locAtPow W p (m+1) r.1 (κ (insert ℓ s))) = b+1)
    (ox : ordExp p (κ (insert ℓ s)) ≤ b+1) (oy : ordExp p (κ (insert r s)) ≤ b+1)
    (hx : BoundedAt k (insert ℓ s) (κ (insert ℓ s)))
    (hy : BoundedAt k (insert r s) (κ (insert r s)))
    (heq : kernelSize σ s = p^(2*(b-k)) * kernelSize σ (insert r (insert ℓ s))) :
    KernelMidpoint σ s ℓ r (b-k) := by
  suffices mid : kernelSize σ (insert ℓ s) = p^(b-k) * kernelSize σ (insert r (insert ℓ s)) ∧
      kernelSize σ (insert r s) = p^(b-k) * kernelSize σ (insert r (insert ℓ s)) by
    refine ⟨?_,mid.1,mid.2.trans mid.1.symm,?_⟩
    · rw [heq,mid.1,two_mul,pow_add,mul_assoc]
    · rw [mid.1,heq,two_mul,pow_add]; ring
  rcases hk.eq_or_lt with rfl | hk
  · rw [Nat.sub_self]
    have aux {t : Finset P} (a : s ⊆ t) (c : t ⊆ insert r (insert ℓ s)) :
        kernelSize σ t = p^0 * kernelSize σ (insert r (insert ℓ s)) :=
      middle_count (by simpa using kernel_shrinks (σ := σ) a)
        (by simpa using kernel_shrinks (σ := σ) c) (by simpa using heq)
    exact ⟨aux (Finset.subset_insert _ _) (Finset.subset_insert _ _),
      aux (Finset.subset_insert _ _) (Finset.insert_subset_insert _ (Finset.subset_insert _ _))⟩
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
  obtain ⟨x,hx',ex,-⟩ := descend_branch hK h2 hρ hg good fx ax hx hk.le ox (r := r) ho
  obtain ⟨y,hy',ey,-⟩ := descend_branch hK h2 hρ hg good fy ay hy hk.le oy (r := ℓ) he
  refine ⟨two_orders hx' hy' ex ey heq,?_⟩
  rw [Finset.insert_comm] at heq ⊢
  exact two_orders hy' hx' ey ex heq

end TauTrack.Corners.InertTwists
