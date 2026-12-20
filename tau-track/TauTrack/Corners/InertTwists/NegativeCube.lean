/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.PairCriterion

/-!
# An extra negative direction costs at least two dimensions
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

/- Move a strict negative class to the order-p layer, preserving all
old zeros and a fresh full-order localization. -/
omit [W.IsElliptic] [IsTotallyComplex K] in
theorem negative_residue {s : Finset P} {x : UpperH K W p m}
    (hx : StrictAt σ s (-1) x) (ex : ordExp p x = b+1) :
    p^b • x ∈ negSlice σ W p m 1 ∧ p^b • x ≠ 0 ∧ ∀ i ∈ s, L i.1 (p^b • x) = 0 := by
  have hk := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) x
  have ax : x ∈ negSlice σ W p m (m+1) :=
    ⟨hx.1,hk,fun g hg => by rw [hx.2.1 g hg,neg_one_zsmul]⟩
  have hy := (negSlice σ W p m (m+1)).nsmul_mem ax (p^b)
  refine ⟨⟨hy.1,?_,hy.2.2⟩,(pow_nsmul_eq_zero_iff_ordExp_le hk b).not.mpr (by omega),
    fun i hi => by rw [map_nsmul,hx.2.2 i hi,smul_zero]⟩
  rw [← mul_smul,← pow_add,Nat.add_comm 1 b]
  exact (pow_nsmul_eq_zero_iff_ordExp_le hk _).mpr ex.le

/-- A negative class vanishing at i forces a second one vanishing
at both i and the new detecting prime r. The bottom detects i. -/
theorem negative_cube (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    (large : p^2 ∣ Nat.card (negSlice σ W p m 1)) :
    p^3 ∣ Nat.card (negSlice σ W p m 1) := by
  obtain ⟨s,hs,ms⟩ := exists_level_max (m := m) pts h2 hρ hB 1
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hs
  have hi := maximal_detects pts h2 hρ hB hv he ms
  have h := mt (negative_strict_iff pts h2 hρ he hi).mpr (not_not.mpr large)
  push Not at h
  obtain ⟨x,hx,nx⟩ := h
  have hk := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) x
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero ((ordExp_eq_zero_iff hk).not.mpr nx)
  obtain ⟨k,hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (he.ge.trans (ms ∅ (by simp))))
  have fs : AtSign ({i} : Finset P) 1 := .inr ⟨by simp,rfl⟩
  obtain ⟨r,hr,-,hrx,hry⟩ := strict_rise pts h2 hρ hB hv fs hk' hx hb ∅
  have hri : r ∉ ({i} : Finset P) := fun a => hr (Finset.mem_union_left _ a)
  have hy := child_strict pts h2 hρ hv fs hk' ms hri
  let y := p^(k+1) • κ (insert r {i})
  have ey : 0 < ordExp p y := by
    unfold y
    rw [ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _)]
    omega
  obtain ⟨c,hc⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ey)
  obtain ⟨ax,-,lx⟩ := negative_residue hx hb
  obtain ⟨ay,ny,ly⟩ := negative_residue hy hc
  have yr : L r.1 (p^c • y) = 0 := by
    have bd := bounded_through pts h2 hρ ms hk' (t := insert r {i}) (Finset.card_insert_le _ _)
    unfold y
    rw [map_nsmul,map_nsmul,bd r (Finset.mem_insert_self _ _),smul_zero]
  have xr : L r.1 (p^b • x) ≠ 0 := by
    rw [map_nsmul]
    exact (pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _) b).not.mpr (by omega)
  let A := negSlice σ W p m 1
  let f := fun j : P => (L j.1).toAddMonoidHom.comp A.subtype
  have order (j : P) (z : A) (hz : L j.1 z.val ≠ 0) : p^1 ∣ addOrderOf (f j z) := by
    have kill : p • L j.1 z.val = 0 := by
      rw [← map_nsmul,show p • z.val = 0 by simpa only [pow_one] using z.property.2.1,map_zero]
    rw [pow_one]
    exact (addOrderOf_eq_prime kill hz).symm.dvd
  have hpair := kernel_pair (I := P) (V := fun j : P => LocalH1Pow W p (m+1) j.1)
    f (s := ∅) (i := i) (j := r) (x := ⟨_,ax⟩) (y := ⟨_,(bottom_residual pts h2 hρ he).1⟩)
    lx (by simp) (order _ _ xr) (order _ _ hi)
  have ht : jointKernel f ∅ = ⊤ := top_unique (fun _ _ j hj => (Finset.notMem_empty j hj).elim)
  rw [ht,Nat.card_congr AddSubgroup.topEquiv.toEquiv] at hpair
  let z : jointKernel f (insert r {i}) :=
    ⟨⟨_,ay⟩,fun j hj => (Finset.mem_insert.mp hj).elim (fun hj => hj.symm ▸ yr) (ly j)⟩
  have hz := addOrderOf_dvd_natCard z
  rw [← AddSubgroup.addOrderOf_coe,← AddSubgroup.addOrderOf_coe] at hz
  have kill : p • (p^c • y) = 0 := by simpa only [pow_one] using ay.2.1
  change addOrderOf (p^c • y) ∣ _ at hz
  rw [addOrderOf_eq_prime kill ny] at hz
  rw [show 3 = 2*1+1 by decide,pow_succ]
  exact (Nat.mul_dvd_mul_left _ hz).trans hpair

end TauTrack.Corners.InertTwists
