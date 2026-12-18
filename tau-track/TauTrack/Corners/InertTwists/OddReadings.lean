/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.OddParents
import TauTrack.Corners.InertTwists.ThirdReading

/-!
# Reading a maximal parent through an arbitrary pair of sites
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


theorem positive_ceiling (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) (ed : M₀ 1 = d+1) (hz : z ∈ G) : p^d • z = 0 := by
  have emp : MaxThrough (m := m) pts h2 hρ ∅ := by
    intro a ha
    have ea := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ha)
    rw [ea]
  have h := (strict_gain pts h2 hρ hB hv (δ := -1) (.inl ⟨by simp,rfl⟩)
    (k := 0) he emp ∅ d).mpr
  rw [neg_neg] at h
  refine h (fun i _ => ?_) z hz
  exact (le_peak pts h2 hρ (by simp : (insert i (∅ : Finset P)).card ≤ 1)).trans
    (by omega)

theorem odd_scaled (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (ow : Odd w.card) (bd : BoundedAt k w (κ w)) : p^(k+1) • κ w ∈ G := by
  refine ⟨branch_selmer good (ring_away pts h2 hρ hv _) bd,fun g hg => ?_,by simp⟩
  rw [map_nsmul,odd_fixed pts h2 hρ hg ow,one_zsmul]

/-- Every odd record has a parent with two crossed readings. At this
parent, any positive Selmer class has local order exponent at most
d - (b-k) + e if the prescribed two-site kernel is killed by p^e. -/
theorem odd_readings (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) (ed : M₀ 1 = d+1)
    (ct : t.card = 2) (kill : ∀ v, StrictAt σ t 1 v → p^e • v = 0)
    (hw : RecordAt pts h2 hρ w b) (ow : Odd w.card)
    (gap : M₀ (w.card-1)+e < b+1) :
    ∃ (s : Finset P) (k : ℕ), s.card + 1 = w.card ∧ Even s.card ∧
      ordExp p (κ s) = k+1 ∧ k < b ∧ b-k ≤ d ∧
      ∀ j ∈ s, ∀ z ∈ G, p^(d-(b-k)+e) • L j.1 z = 0 := by
  obtain ⟨s,i,r,k,cs,es,his,hr,ek,lt,bi,br,rx,iy⟩ :=
    odd_parents pts h2 hρ hB hv he hw ow ∅
  have hrs : r ∉ s := fun a => hr (Finset.mem_union_left _ a)
  let X := p^(k+1) • κ (insert i s)
  let Y := p^(k+1) • κ (insert r s)
  have hx : X ∈ G := odd_scaled pts h2 hρ hv
    (by rw [Finset.card_insert_of_notMem his,cs]; exact ow) bi
  have hy : Y ∈ G := odd_scaled pts h2 hρ hv
    (by rw [Finset.card_insert_of_notMem hrs,cs]; exact ow) br
  have ex : ordExp p (L r.1 X) = b-k := by
    unfold X
    rw [map_nsmul,ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _),rx]; omega
  have ey : ordExp p (L i.1 Y) = b-k := by
    unfold Y
    rw [map_nsmul,ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _),iy]; omega
  have cap {v : H} (h : v ∈ G) := positive_ceiling pts h2 hρ hB hv he ed h
  have width := ex.ge.trans ((local_le_global r X).trans (ordExp_le_of_pow_nsmul (cap hx)))
  have prev := le_peak pts h2 hρ (by omega : s.card ≤ w.card-1)
  have big : e < b-k := by omega
  refine ⟨s,k,cs,es,ek,lt,width,?_⟩
  intro j hj z hz
  let V := p^(d-(b-k)) • z
  have kv : p^(b-k) • V = 0 := by
    unfold V
    rw [← mul_smul,← pow_add,Nat.add_sub_of_le width]
    exact cap hz
  have eq := third_reading (hK := hK) (good := good) h2 (i := i) (r := r) (j := j)
    ct kill hx hy (show V ∈ G from (G).nsmul_mem hz _)
    (by unfold X; rw [map_nsmul,bi i (Finset.mem_insert_self _ _)])
    (by unfold Y; rw [map_nsmul,br r (Finset.mem_insert_self _ _)]) ex ey
    (by unfold X; rw [map_nsmul,bi j (Finset.mem_insert_of_mem hj)])
    (by unfold Y; rw [map_nsmul,br j (Finset.mem_insert_of_mem hj)]) kv big
  unfold V at eq
  rw [map_nsmul,← mul_smul,← pow_add,Nat.add_comm e] at eq
  exact eq

end TauTrack.Corners.InertTwists
