/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.OddRecord
import TauTrack.Corners.InertTwists.LevelMaximum

/-!
# Choosing a common parent across an entire odd record level
-/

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
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 100000

local notation "L" => locAtPow W p (m+1)

local notation "H" => UpperH K W p m
variable {s t w : Finset (KolyvaginPlacePowAway K W p (m+1) B)}
    {i j r : KolyvaginPlacePowAway K W p (m+1) B} {x y z : UpperH K W p m} {u e : ℕ}


open private bounded_max from TauTrack.Corners.InertTwists.LevelMaximum

/-- Maximize over the even proper subsets of *all* records at this
level. Thus after replacing one prime, the same local bound still holds.
The common parent need not maximize among all supports of its size. -/
theorem odd_parents (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) (hw : RecordAt pts h2 hρ w b)
    (ow : Odd w.card) (avoid : Finset P) :
    ∃ (s : Finset P) (i r : P) (k : ℕ),
      s.card + 1 = w.card ∧ Even s.card ∧ i ∉ s ∧ r ∉ s ∪ avoid ∧
      ordExp p (κ s) = k+1 ∧ k < b ∧
      BoundedAt k (insert i s) (κ (insert i s)) ∧
      BoundedAt k (insert r s) (κ (insert r s)) ∧
      ordExp p (L r.1 (κ (insert i s))) = b+1 ∧
      ordExp p (L i.1 (κ (insert r s))) = b+1 := by
  let A := {s : Finset P | Even s.card ∧ ∃ v : Finset P,
    v.card = w.card ∧ RecordAt pts h2 hρ v b ∧ s ⊂ v}
  have emp : (∅ : Finset P) ∈ A := by
    refine ⟨by simp,w,rfl,hw,Finset.empty_ssubset.mpr ?_⟩
    exact Finset.card_pos.mp ow.pos
  obtain ⟨s,⟨es,v,cv,hv',sub⟩,top⟩ := bounded_max (fun t => ordExp p (κ t)) A ∅ emp
    (m+1) (fun _ => ordExp_le_zmod (N := m+1) _)
  have pos := he.ge.trans (top _ emp)
  obtain ⟨k,ek⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ordExp p (κ s) ≠ 0)
  have lt := hv'.2.2 _ (Finset.card_lt_card sub)
  have bd (u : Finset P) (cu : u.card = w.card) (hu : RecordAt pts h2 hρ u b) :
      BoundedAt k u (κ u) := by
    intro j hj
    have ej : Even (u.erase j).card := by
      rw [Nat.even_iff]
      have eq := Finset.card_erase_add_one hj
      have odd := Nat.odd_iff.mp ow
      omega
    rw [pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _),(edge_order pts h2 hρ hj).1]
    exact (local_le_global j _).trans ((top _ ⟨ej,u,cu,hu,Finset.erase_ssubset hj⟩).trans ek.le)
  have fv : AtSign v 1 := .inr ⟨by rwa [cv],rfl⟩
  obtain ⟨r,hr,i,_,his,eq,_,rx,iy,er⟩ := inside_rise pts h2 hρ hB hv hv' fv
    (.inl ⟨es,rfl⟩) sub ek (bd v cv hv') avoid
  have hrs : r ∉ s ∪ avoid := fun a => hr (Finset.union_subset_union sub.1 (Finset.Subset.refl _) a)
  have rs : r ∉ s := fun a => hrs (Finset.mem_union_left _ a)
  have ci : (insert i s).card = w.card := eq ▸ cv
  have cs : s.card + 1 = w.card := (Finset.card_insert_of_notMem his).symm.trans ci
  have cr : (insert r s).card = w.card := (Finset.card_insert_of_notMem rs).trans cs
  have recR : RecordAt pts h2 hρ (insert r s) b :=
    ⟨fun t ht => (hw.1 _ (ht.trans cr.le)).trans (hw.2.1.trans er.symm).le,
      er,fun t ht => hw.2.2 _ (ht.trans_le cr.le)⟩
  refine ⟨s,i,r,k,cs,es,his,hrs,ek,by omega,?_,bd _ cr recR,?_,iy⟩
  · rw [← eq]
    exact bd v cv hv'
  rwa [← eq]

end TauTrack.Corners.InertTwists
