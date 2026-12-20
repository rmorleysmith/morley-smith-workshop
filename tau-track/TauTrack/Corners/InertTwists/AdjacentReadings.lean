/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.QuadraticGap

/-!
# Reading the two signs at the same fresh prime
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


attribute [local instance] strict_finite
local notation "M₀" => peak (m := m) pts h2 hρ
local notation "G₀" => strictGroup σ (∅ : Finset P) 1

local notation "G₁" => strictGroup σ (∅ : Finset P) (-1)
set_option quotPrecheck false
local notation "S" => (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1))

omit [IsTotallyComplex K] [W.IsElliptic] in
theorem strict_site_factor {s : Finset P} {δ : ℤ} {i : P} {x : UpperH K W p m}
    (hx : StrictAt σ s δ x) (ex : ordExp p (L i.1 x) = d) :
    p^d * Nat.card (strictGroup σ (insert i s) δ) ∣ Nat.card (strictGroup σ s δ) := by
  let f := strictLoc σ s δ i
  let e : strictGroup σ (insert i s) δ ≃ f.ker :=
    { toFun y := ⟨⟨y.val,y.property.1,y.property.2.1,fun j hj =>
        y.property.2.2 j (Finset.mem_insert_of_mem hj)⟩,
        y.property.2.2 i (Finset.mem_insert_self _ _)⟩
      invFun y := ⟨y.val.val,y.val.property.1,y.val.property.2.1,fun j hj => by
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact y.property
        exact y.val.property.2.2 j hj⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have hr := addOrderOf_dvd_natCard (⟨L i.1 x,⟨⟨x,hx⟩,rfl⟩⟩ : f.range)
  rw [← AddSubgroup.addOrderOf_coe] at hr
  change addOrderOf (L i.1 x) ∣ _ at hr
  rw [addOrderOf_eq_pow_ordExp (pow_nsmul_eq_zero_of_zmodModule
    (p := p) (N := m+1) _),ex] at hr
  rw [← AddSubgroup.card_ker_mul_card_range f, Nat.card_congr e,mul_comm]
  exact Nat.mul_dvd_mul_left _ hr

/-- One prime reads the parent and a top class of the other sign.
Only a single maximizing extension has to exist in advance. -/
theorem adjacent_readings (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} {δ : ℤ} (fs : AtSign s δ) (ms : MaxThrough pts h2 hρ s)
    (es : ordExp p (κ s) = k+1)
    {j : P} (hj : j ∉ s) (mj : MaxThrough pts h2 hρ (insert j s))
    (avoid : Finset P) :
    ∃ r ∉ s ∪ avoid, MaxThrough pts h2 hρ (insert r s) ∧
      ordExp p (L r.1 (κ s)) = k+1 ∧
      p^(ordExp p (κ (insert r s)) - (k+1)) * Nat.card (strictGroup σ (insert r s) (-δ)) ∣
        Nat.card (strictGroup σ s (-δ)) := by
  let x := p^(k+1) • κ (insert j s)
  have hx : StrictAt σ s (-δ) x := child_strict pts h2 hρ hv fs es ms hj
  have ex : ordExp p x = ordExp p (κ (insert j s)) - (k+1) :=
    ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _) _
  suffices ∃ r ∉ s ∪ avoid, ordExp p (L r.1 (κ s)) = k+1 ∧
      ordExp p (L r.1 x) = ordExp p x ∧ ordExp p (κ (insert j s)) ≤ ordExp p (κ (insert r s)) by
    obtain ⟨r,hr,det,read,le⟩ := this
    have cr : (insert r s).card = (insert j s).card := by
      rw [Finset.card_insert_of_notMem hj,Finset.card_insert_of_notMem
        (show r ∉ s from fun h => hr (Finset.mem_union_left _ h))]
    refine ⟨r,hr,fun t ht => (mj t (ht.trans cr.le)).trans le,det,?_⟩
    rw [le_antisymm (mj _ cr.le) le,← ex]
    exact strict_site_factor hx read
  by_cases zero : ordExp p x = 0
  · obtain ⟨r,hr,det⟩ := detect_fresh pts h2 hρ hB s avoid
    refine ⟨r,hr,det.trans es,le_antisymm (local_le_global r _) (by omega),?_⟩
    have grow := (grow_singular pts h2 hρ
      (show r ∉ s from fun h => hr (Finset.mem_union_left _ h))).1
    omega
  obtain ⟨d,ed⟩ := Nat.exists_eq_succ_of_ne_zero zero
  obtain ⟨r,hr,det,read,le⟩ := strict_rise pts h2 hρ hB hv fs es hx ed avoid
  exact ⟨r,hr,det,read.trans ed.symm,by omega⟩

end TauTrack.Corners.InertTwists
