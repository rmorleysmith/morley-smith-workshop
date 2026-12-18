/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.TwoCoordinates

/-!
# Two independent classes bound the remaining local readings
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
local notation "G" => strictGroup σ (∅ : Finset P) 1
local notation "M₀" => peak (m := m) pts h2 hρ
variable {s t w : Finset (KolyvaginPlacePowAway K W p (m+1) B)}
    {i j r : KolyvaginPlacePowAway K W p (m+1) B} {x y z : UpperH K W p m} {u e : ℕ}


include hK good h2 in
/-- Two crossed classes of order p^u vanishing at j leave no other
reading at j above depth k among classes killed by p^u, if two
prescribed sites already have common kernel killed by p^k. -/
theorem third_reading (ct : t.card = 2)
    (kill : ∀ v, StrictAt σ t 1 v → p^k • v = 0)
    (hx : x ∈ G) (hy : y ∈ G) (hz : z ∈ G)
    (ix : L i.1 x = 0) (ry : L r.1 y = 0)
    (rx : ordExp p (L r.1 x) = u) (iy : ordExp p (L i.1 y) = u)
    (jx : L j.1 x = 0) (jy : L j.1 y = 0)
    (kz : p^u • z = 0) (lt : k < u) : p^k • L j.1 z = 0 := by
  obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp ct
  obtain ⟨f,hf⟩ := strict_coordinate (hK := hK) (σ := σ) h2 a (good _ a.2)
    (by decide : (1 : ℤ)*1=1)
  obtain ⟨g,hg⟩ := strict_coordinate (hK := hK) (σ := σ) h2 b (good _ b.2)
    (by decide : (1 : ℤ)*1=1)
  obtain ⟨c,hc⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (strict_span (hK := hK) h2 r (good _ r.2) (by decide : (1 : ℤ)*1=1) hx rx hz kz)
  obtain ⟨d,hd⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (strict_span (hK := hK) h2 i (good _ i.2) (by decide : (1 : ℤ)*1=1) hy iy hz kz)
  let v : G := ⟨z - c • x - d • y,(G).sub_mem ((G).sub_mem hz ((G).zsmul_mem hx c)) ((G).zsmul_mem hy d)⟩
  have iv : L i.1 v.val = 0 := by
    change L i.1 (z - c • x - d • y) = 0
    rw [map_sub,map_sub,map_zsmul,map_zsmul,ix,hd]; simp
  have rv : L r.1 v.val = 0 := by
    change L r.1 (z - c • x - d • y) = 0
    rw [map_sub,map_sub,map_zsmul,map_zsmul,ry,hc]; simp
  have jv : L j.1 v.val = L j.1 z := by
    change L j.1 (z - c • x - d • y) = _
    rw [map_sub,map_sub,map_zsmul,map_zsmul,jx,jy]; simp
  have zero (l : P) (v₁ v₂ v₃ : G) (a₁ a₂ : ℤ)
      (h : f (v₁ - a₁ • v₂ - a₂ • v₃) = 0 ∧ g (v₁ - a₁ • v₂ - a₂ • v₃) = 0)
      (h₂ : L l.1 v₂.val = 0) (h₃ : L l.1 v₃.val = 0) : p^k • L l.1 v₁.val = 0 := by
    let w := v₁ - a₁ • v₂ - a₂ • v₃
    have kw : p^k • w.val = 0 := by
      refine kill w.val ⟨w.property.1,w.property.2.1,fun n hn => ?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hn
      rcases hn with rfl|rfl
      · exact (hf _).mp h.1
      exact (hg _).mp h.2
    have eq : L l.1 w.val = L l.1 v₁.val := by
      change L l.1 (v₁.val - a₁ • v₂.val - a₂ • v₃.val) = _
      rw [map_sub,map_sub,map_zsmul,map_zsmul,h₂,h₃]; simp
    rw [← eq,← map_nsmul,kw,map_zero]
  let X : G := ⟨x,hx⟩
  let Y : G := ⟨y,hy⟩
  rcases two_coordinates f g X Y v with ⟨a',b',h⟩|⟨a',b',h⟩|⟨a',b',h⟩
  · exact (lt.not_ge (rx.ge.trans (ordExp_le_of_pow_nsmul (zero r X Y v a' b' h ry rv)))).elim
  · exact (lt.not_ge (iy.ge.trans (ordExp_le_of_pow_nsmul (zero i Y X v a' b' h ix iv)))).elim
  rw [← jv]
  exact zero j v X Y a' b' h jx jy

end TauTrack.Corners.InertTwists
