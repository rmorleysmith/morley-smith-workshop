/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.OddFactorTest
import TauTrack.Corners.InertTwists.StrictThird


/-!
# A common parent controls every smaller strict group
-/

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A : ℤ}
    {p : ℕ} [hp : Fact p.Prime] {n m : ℕ}

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    (D : ReadySource hK hd N q E W) (hc : D.Complete)
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)

local notation "T" => D.doubled hc σ p (Set.Subset.refl _)
local notation "P" => KolyvaginPlacePowAway K W p (m+1) D.excluded
local notation "κ" => ringClassKappa (m := m) T h2 hρ

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "M₀" => peak (m := m) T h2 hρ
local notation "L" => locAtPow W p (m+1)

attribute [local instance] strict_finite
local notation "J" => (fun (s : Finset P) => strictGroup σ s 1)
local notation "c₀" => invFactorExp p (J ∅)
local notation "e₀" => (M₀ 2 - M₀ 1)

local notation "H" => UpperH K W p m

/-- The bound holds simultaneously for all subsets of the parent.
The two coordinates are taken *inside* the indicated strict group. -/
def InteriorBound (σ : K →ₐ[ℚ] SeparableClosure ℚ) {B : Set (HeightOneSpectrum (𝓞 ℚ))}
    (s : Finset (KolyvaginPlacePowAway K W p (m+1) B)) (u : ℕ) : Prop :=
  ∀ t ⊆ s, ∀ j ∈ s, ∀ z : H, StrictAt σ t 1 z → p^u • z = 0 →
    p^(invFactorExp p (strictGroup σ t 1) 2) • L j.1 z = 0

theorem ReadySource.interior_parent (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (on : Odd n) (rise : M₀ (n-1) < M₀ n) :
    ∃ (s : Finset P) (u : ℕ), s.card+1 = n ∧ Even s.card ∧
      ordExp p (κ s) + u = M₀ n ∧ u ≤ M₀ 1-1 ∧ (∃ i ∉ s, MaxThrough T h2 hρ (insert i s)) ∧ InteriorBound σ s u := by
  obtain ⟨hv,he,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  have hB := D.finite_excluded
  have start (l : ℕ) : 1 ≤ M₀ l :=
    he.ge.trans (le_peak T h2 hρ (by simp : (∅ : Finset P).card ≤ l))
  obtain ⟨d,ed⟩ := Nat.exists_eq_succ_of_ne_zero (by have := start 1; omega : M₀ 1 ≠ 0)
  obtain ⟨b,eb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M₀ n ≠ 0)
  obtain ⟨w,cw,mw⟩ := exists_level_max (m := m) T h2 hρ hB n
  have top := peak_eq T h2 hρ mw
  rw [cw] at top
  have hw : RecordAt T h2 hρ w b := by
    refine ⟨mw,top.symm.trans eb,fun v hv' => ?_⟩
    exact (le_peak T h2 hρ (by omega : v.card ≤ n-1)).trans (by omega)
  have ow : Odd w.card := by rwa [cw]
  obtain ⟨s,i,r,k,cs,es,his,hr,ek,lt,bi,br,rx,iy⟩ :=
    odd_parents T h2 hρ hB hv he hw ow ∅
  have hrs : r ∉ s := fun a => hr (Finset.mem_union_left _ a)
  let X := p^(k+1) • κ (insert i s)
  let Y := p^(k+1) • κ (insert r s)
  have hx : X ∈ J ∅ := odd_scaled T h2 hρ hv
    (by rw [Finset.card_insert_of_notMem his,cs]; exact ow) bi
  have hy : Y ∈ J ∅ := odd_scaled T h2 hρ hv
    (by rw [Finset.card_insert_of_notMem hrs,cs]; exact ow) br
  have ex : ordExp p (L r.1 X) = b-k := by
    unfold X
    rw [map_nsmul,ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _),rx]; omega
  have ey : ordExp p (L i.1 Y) = b-k := by
    unfold Y
    rw [map_nsmul,ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _),iy]; omega
  have cap {v : H} (h : v ∈ J ∅) := positive_ceiling T h2 hρ hB hv he ed h
  have width := ex.ge.trans ((local_le_global r X).trans (ordExp_le_of_pow_nsmul (cap hx)))
  have child : MaxThrough T h2 hρ (insert i s) := by
    intro v cv
    rw [Finset.card_insert_of_notMem his,cs] at cv
    exact (mw v cv).trans ((hw.2.1.trans rx.symm).le.trans (local_le_global r _))
  refine ⟨s,b-k,cs.trans cw,es,by omega,by omega,⟨i,his,child⟩,?_⟩
  intro t sub j hj z hz kz
  have xt : X ∈ J t := ⟨hx.1,hx.2.1,fun a ha => by
    unfold X; rw [map_nsmul,bi a (Finset.mem_insert_of_mem (sub ha))]⟩
  have yt : Y ∈ J t := ⟨hy.1,hy.2.1,fun a ha => by
    unfold Y; rw [map_nsmul,br a (Finset.mem_insert_of_mem (sub ha))]⟩
  by_cases big : invFactorExp p (J t) 2 < b-k
  · exact strict_third_reading (hK := hK) (good := D.goodAt D.subset_excluded) h2
      (i := i) (r := r) (j := j) le_rfl xt yt hz
      (by unfold X; rw [map_nsmul,bi i (Finset.mem_insert_self _ _)])
      (by unfold Y; rw [map_nsmul,br r (Finset.mem_insert_self _ _)]) ex ey
      (by unfold X; rw [map_nsmul,bi j (Finset.mem_insert_of_mem hj)])
      (by unfold Y; rw [map_nsmul,br j (Finset.mem_insert_of_mem hj)]) kz big
  rw [← map_nsmul,(pow_nsmul_eq_zero_iff_ordExp_le
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) z) _).mpr
    ((ordExp_le_of_pow_nsmul kz).trans (le_of_not_gt big)),map_zero]

end TauTrack.Corners.InertTwists
