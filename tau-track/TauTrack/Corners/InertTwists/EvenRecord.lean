/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.JumpProfile

/-!
# A square divisor in the negative Selmer group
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


open private neg_multiple from TauTrack.Corners.InertTwists.ExchangeObstruction

/-- The negative part killed by p^d inside the depth m+1 Selmer group over K. -/
def negSlice (σ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ)
    (p m d : ℕ) [Fact p.Prime] : AddSubgroup (UpperH K W p m) where
  carrier := {x | x ∈ (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1)) ∧ p^d • x = 0 ∧
    ∀ g : AbsoluteGaloisGroup ℚ, g ∉ σ.fieldRange.fixingSubgroup →
      galoisConj ℚ K σ W (p^(m+1)) g x = -x}
  zero_mem' := ⟨AddSubgroup.zero_mem _,smul_zero _,fun _ _ => by rw [map_zero,neg_zero]⟩
  add_mem' := by
    rintro x y ⟨hx,ex,fx⟩ ⟨hy,ey,fy⟩
    exact ⟨AddSubgroup.add_mem _ hx hy,by rw [nsmul_add,ex,ey,zero_add],
      fun g hg => by rw [map_add,fx g hg,fy g hg,neg_add]⟩
  neg_mem' := by
    rintro x ⟨hx,ex,fx⟩
    exact ⟨AddSubgroup.neg_mem _ hx,by rw [neg_multiple,ex,neg_zero],
      fun g hg => by rw [map_neg,fx g hg]⟩

local notation "L" => locAtPow W p (m+1)

theorem neg_witness
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {w : Finset P} (hw : RecordAt pts h2 hρ w b) (ew : Even w.card)
    (ha : ∀ t : Finset P, t.card < w.card → ordExp p (κ t) ≤ k+1)
    {r : P} (hr : ordExp p (L r.1 (κ w)) = b+1) :
    ∃ x : negSlice σ W p m (b-k), (∀ i ∈ w, L i.1 x.val = 0) ∧
      addOrderOf (L r.1 x.val) = p^(b-k) := by
  have hx := record_bounded pts h2 hρ (w := w) ha
  have hz : p^(b-k) • (p^(k+1) • κ w) = 0 := by
    rw [← mul_smul,← pow_add,pow_nsmul_eq_zero_iff_ordExp_le
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _),hw.2.1]
    omega
  have hf : p^(k+1) • κ w ∈ negSlice σ W p m (b-k) := by
    refine ⟨branch_selmer good (ring_away pts h2 hρ hv _) hx,hz,fun g hg => ?_⟩
    rw [map_nsmul,even_sign pts h2 hρ hg ew,neg_multiple]
  refine ⟨⟨_,hf⟩,fun i hi => (map_nsmul _ _ _).trans (hx i hi),?_⟩
  change addOrderOf (L r.1 (p^(k+1) • κ w)) = _
  rw [map_nsmul,addOrderOf_eq_pow_ordExp (pow_nsmul_eq_zero_of_zmodModule
    (p := p) (N := m+1) _),ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule
    (p := p) (N := m+1) _),hr,Nat.add_sub_add_right]

/-- A strict even rise with a surviving odd subset costs a square factor
in the negative Selmer group. The bound also works at intermediate depths. -/
theorem even_record_lower (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {w : Finset P} (hw : RecordAt pts h2 hρ w b) (ew : Even w.card)
    (ha : ∀ t : Finset P, t.card < w.card → ordExp p (κ t) ≤ k+1)
    (anc : HasAncestor pts h2 hρ w (-1)) :
    p^(2*(b-k)) ∣ Nat.card (negSlice σ W p m (b-k)) := by
  obtain ⟨r,hr,i,hi,s,his,ew',hx,hy,hw'⟩ :=
    record_pair pts h2 hρ hB hv hw (.inl ⟨ew,rfl⟩) anc ∅
  have hrs : r ∉ s := fun h => hr (Finset.mem_union_left _ (ew'.symm ▸ Finset.mem_insert_of_mem h))
  have hc : (insert r s).card = w.card := by
    rw [ew',Finset.card_insert_of_notMem his,Finset.card_insert_of_notMem hrs]
  obtain ⟨x,ax,ex⟩ := neg_witness pts h2 hρ hv hw ew ha (r := r) hx
  obtain ⟨y,-,ey⟩ := neg_witness pts h2 hρ hv hw' (hc.symm ▸ ew)
    (k := k) (fun t h => ha _ (h.trans_le hc.le)) (r := i) hy
  let f := fun j : P => (L j.1).toAddMonoidHom.comp (negSlice σ W p m (b-k)).subtype
  have h := kernel_pair (I := P) (V := fun j : P => LocalH1Pow W p (m+1) j.1)
    f (p := p) (d := b-k) (s := ∅) (i := i) (j := r) (x := x) (y := y)
    (fun j hj => ax j (by simp at hj; exact hj.symm ▸ hi))
    (by simp) ex.symm.dvd ey.symm.dvd
  have ht : jointKernel f ∅ = ⊤ := by
    exact top_unique (fun _ _ j hj => (Finset.notMem_empty j hj).elim)
  rw [ht,Nat.card_congr AddSubgroup.topEquiv.toEquiv] at h
  exact (dvd_mul_right _ _).trans h

end TauTrack.Corners.InertTwists
