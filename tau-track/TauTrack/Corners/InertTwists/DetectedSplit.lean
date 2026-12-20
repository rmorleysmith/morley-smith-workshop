/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.StrictSplit
import TauTrack.Corners.InertTwists.LevelPeaks

/-!
# Splitting a pair using a detector of the child alone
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
/-- A triangular change of generators. Only x must already be zero
at its own site. The second generator may be adjusted at r. -/
theorem triangular_split {δ : ℤ} (hd : δ * δ = 1)
    (hx : StrictAt σ s δ x) (hy : StrictAt σ s δ y)
    (kill : ∀ v, StrictAt σ s δ v → p^d • v = 0)
    (ix : L i.1 x = 0) (rx : ordExp p (L r.1 x) = d) (iy : ordExp p (L i.1 y) = d) :
    Nonempty ((ZMod (p^d) × ZMod (p^d)) × strictGroup σ (insert r (insert i s)) δ
      ≃+ strictGroup σ s δ) := by
  let A := strictGroup σ s δ
  let X : A := ⟨x,hx⟩
  obtain ⟨a,ha⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (strict_span (hK := hK) h2 r (good _ r.2) hd hx rx hy (kill _ hy))
  let Y : A := ⟨y - a • x,A.sub_mem hy (A.zsmul_mem hx a)⟩
  let f := strictLoc σ s δ i
  let g := strictLoc σ s δ r
  have zy : L r.1 Y.val = 0 := by
    change L r.1 (y - a • x) = 0
    rw [map_sub,map_zsmul,ha,sub_self]
  have oy : ordExp p (L i.1 Y.val) = d := by
    change ordExp p (L i.1 (y - a • x)) = d
    rw [map_sub,map_zsmul,ix,smul_zero,sub_zero,iy]
  have order (j : P) (v : A) (h : ordExp p (L j.1 v.val) = d) :
      addOrderOf (L j.1 v.val) = p^d := by
    rw [addOrderOf_eq_pow_ordExp (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _),h]
  have : NeZero (p^d) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨iso,-⟩ := split_readings (n := p^d) f g (x := X) (y := Y)
    (Subtype.ext (kill _ X.property)) (Subtype.ext (kill _ Y.property)) ix zy
    (order r X rx) (order i Y oy)
    (fun v => strict_span (hK := hK) h2 i (good _ i.2) hd Y.property oy v.property (kill _ v.property))
    (fun v => strict_span (hK := hK) h2 r (good _ r.2) hd X.property rx v.property (kill _ v.property))
  exact ⟨((AddEquiv.refl _).prodCongr (strictKernelEquiv σ s δ i r)).trans iso⟩

/-- The second prime only needs to detect the maximizing child.
A separate auxiliary prime reads both parent and child. -/
theorem detected_split (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {δ : ℤ} (fs : AtSign s δ) (ms : MaxThrough pts h2 hρ s)
    (es : ordExp p (κ s) = k+1) (hi : i ∉ s)
    (mi : MaxThrough pts h2 hρ (insert i s))
    (det : ordExp p (L r.1 (κ (insert i s))) = ordExp p (κ (insert i s)))
    (ed : ordExp p (κ (insert i s)) = k+1+d) :
    Nonempty ((ZMod (p^d) × ZMod (p^d)) × strictGroup σ (insert r (insert i s)) (-δ)
      ≃+ strictGroup σ s (-δ)) ∧
    ∀ v, StrictAt σ s (-δ) v → p^d • v = 0 := by
  have bound (j : P) (hj : j ∉ s) : ordExp p (κ (insert j s)) ≤ k+1+d :=
    (mi _ (by rw [Finset.card_insert_of_notMem hi,Finset.card_insert_of_notMem hj])).trans ed.le
  have kill := (strict_gain pts h2 hρ hB hv fs es ms ∅ d).mpr
    (fun j hj => bound j (fun h => hj (Finset.mem_union_left _ h)))
  let X := p^(k+1) • κ (insert i s)
  have hx : StrictAt σ s (-δ) X := child_strict pts h2 hρ hv fs es ms hi
  have ix : L i.1 X = 0 := by
    unfold X
    rw [map_nsmul,bounded_through pts h2 hρ ms es (Finset.card_insert_le _ _) i
      (Finset.mem_insert_self _ _)]
  have rx : ordExp p (L r.1 X) = d := by
    unfold X
    rw [map_nsmul,ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _),
      det,ed,Nat.add_sub_cancel_left]
  have hd : -δ * -δ = 1 := by rcases fs with ⟨-,rfl⟩ | ⟨-,rfl⟩ <;> decide
  refine ⟨?_,kill⟩
  cases d with
  | zero =>
    exact triangular_split (hK := hK) (good := good) h2 hd hx hx kill ix rx
      (by rw [ix]; exact (ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule
        (p := p) (N := m+1) _)).mpr rfl)
  | succ a =>
    have ex : ordExp p X = a+1 := by
      unfold X
      rw [ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _),
        ed,Nat.add_sub_cancel_left]
    obtain ⟨j,hj,ej,jx,-⟩ := strict_rise pts h2 hρ hB hv fs es hx ex {i}
    rw [Finset.union_singleton] at hj
    have js : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
    have iy := strict_reverse pts h2 hρ hv fs es ms hi hj ej ed.le (bound j js) jx
    exact triangular_split (hK := hK) (good := good) h2 hd hx
      (child_strict pts h2 hρ hv fs es ms js) kill ix rx iy

end TauTrack.Corners.InertTwists
