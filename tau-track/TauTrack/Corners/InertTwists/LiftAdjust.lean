/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.LiftCross

/-!
# Removing the two local readings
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
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 240000

local notation "L" => locAtPow W p (m+1)

local notation "H" => UpperH K W p m
variable {F : Finset (KolyvaginPlacePowAway K W p (m+1) B)}
    {t i j r : KolyvaginPlacePowAway K W p (m+1) B} {x y z : UpperH K W p m}

/-- The test class has one residual nonzero reading and zero readings on F. -/
structure FixedProbe (σ : K →ₐ[ℚ] SeparableClosure ℚ) (t : P) (F : Finset P) (x : H) : Prop where
  fixed : FixedReading σ x
  away : AwayAt {t} x
  kill : p • L t.1 x = 0
  ne : L t.1 x ≠ 0
  zero : ∀ i ∈ F, L i.1 x = 0

/-- The two lifts have independent readings after multiplication by p. -/
structure LiftPair (σ : K →ₐ[ℚ] SeparableClosure ℚ) (t : P) (F : Finset P)
    (i j : P) (y z : H) (d : ℕ) : Prop where
  left : SilentLift σ t F i y
  right : SilentLift σ t F j z
  first : i ∉ insert t F
  second : j ∉ insert t F
  pivot : i = j ∨ ordExp p (L i.1 (p • y)) < d
  cap : ordExp p (p • y) ≤ d ∧ ordExp p (p • z) ≤ d
  pos : 0 < d
  ji : ordExp p (L j.1 (p • y)) = d
  ij : ordExp p (L i.1 (p • z)) = d

section

variable {V : Type*} [AddCommGroup V]

omit [W.IsElliptic] [IsTotallyComplex K] [IsGalois ℚ K] hp in
theorem lift_distrib (n : ℕ) (x y : V) (a : ℤ) :
    n • (x - a • y) = n • x - a • (n • y) := by rw [smul_sub,smul_comm n a]

omit [W.IsElliptic] [IsTotallyComplex K] [IsGalois ℚ K] in
theorem lift_triangular {v w : V} (kv : p^(m+1) • v = 0) (kw : p^(m+1) • w = 0)
    (ev : ordExp p v = d) (ew : ordExp p w < d) (c : ℤ) :
    ordExp p (v - c • w) = d := by
  have ky := (pow_nsmul_eq_zero_iff_ordExp_le kw (d-1)).mpr (by omega)
  have kz := (pow_nsmul_eq_zero_iff_ordExp_le kv d).mpr ev.le
  have ky' := (pow_nsmul_eq_zero_iff_ordExp_le kw d).mpr ew.le
  have high : p^d • (v - c • w) = 0 := by
    rw [lift_distrib,kz,ky',smul_zero,sub_self]
  apply le_antisymm (ordExp_le_of_pow_nsmul high)
  by_contra! low
  have h0 := (pow_nsmul_eq_zero_iff_ordExp_le high (d-1)).mpr (by omega)
  rw [lift_distrib,ky,smul_zero,sub_zero] at h0
  have le := ordExp_le_of_pow_nsmul h0
  omega

omit [W.IsElliptic] [IsTotallyComplex K] [IsGalois ℚ K] hp in
theorem lift_mem {n : ℕ} [Module (ZMod n) V] (U : Submodule (ZMod n) V)
    {x y : V} (hx : x ∈ U) (hy : y ∈ U) (a : ℤ) : x - a • y ∈ U :=
  U.sub_mem hx (U.toAddSubgroup.zsmul_mem hy a)

omit [W.IsElliptic] [IsTotallyComplex K] [IsGalois ℚ K] hp in
theorem lift_not_mem {n : ℕ} [Module (ZMod n) V] (U : Submodule (ZMod n) V)
    {x y : V} (hx : x ∉ U) (hy : y ∈ U) (a : ℤ) : x - a • y ∉ U :=
  fun h => hx (by simpa only [sub_add_cancel] using U.add_mem h (U.toAddSubgroup.zsmul_mem hy a))

omit [W.IsElliptic] [IsTotallyComplex K] [IsGalois ℚ K] hp in
private theorem lift_normalize (v w x : V) (a b c : ℤ) :
    x - (a-b*c) • v - b • w = x - a • v - b • (w - c • v) := by
  rw [sub_smul,mul_smul,smul_sub]; abel

end

variable {A : Finset (KolyvaginPlacePowAway K W p (m+1) B)}

include hK h2 good in
theorem LiftPair.clear (h : LiftPair σ t F i j y z d)
    (hx : FixedReading σ x) (ax : AwayAt A x) (hi : i ∉ A) (hj : j ∉ A)
    (ex : ordExp p x ≤ d) :
    ∃ a b : ℤ, ∀ r ∈ ({i,j} : Finset P), L r.1 (x - a • (p • y) - b • (p • z)) = 0 := by
  have left := h.left.strict
  have right := h.right.strict
  have un (v : H) (r : P) (hv : v ∈ (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1))) :
      L r.1 v ∈ unramifiedAtPow W p (m+1) r.1 := by
    rw [mem_selmerGroup_iff,mem_shafarevichTateGroup_iff] at hv
    exact (condition_iff_unramified r.1 (good _ r.2) v).mp (hv _)
  obtain ⟨a,ha⟩ := fixed_span (hK := hK) h2 hx left.2.1
    (ax.unramified hj (good _ j.2) le_rfl) (un _ j left.1) h.ji ex
  rcases h.pivot with eq | lt
  · refine ⟨a,0,fun r hr => ?_⟩
    have er : r = j := by simpa [eq] using hr
    rw [er,zero_zsmul,sub_zero,map_sub,map_zsmul,ha,sub_self]
  obtain ⟨c,hc⟩ := AddSubgroup.mem_zmultiples_iff.mp (strict_span (hK := hK) h2 j (good _ j.2) (by decide : (1 : ℤ)*1=1)
    left h.ji right ((pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _) _).mpr h.cap.2))
  let G := strictGroup σ F 1
  let w := p • z - c • (p • y)
  have hw : w ∈ G := G.sub_mem right (G.zsmul_mem left c)
  have jw : L j.1 w = 0 := by unfold w; rw [map_sub,map_zsmul,hc,sub_self]
  have iw : ordExp p (L i.1 w) = d := by
    have k (u : LocalH1Pow W p (m+1) i.1) := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) u
    unfold w
    rw [map_sub,map_zsmul]
    exact lift_triangular (k _) (k _) h.ij lt c
  let v := x - a • (p • y)
  have fv : FixedReading σ v := hx.reduce left.2.1 a
  have uv : L i.1 v ∈ unramifiedAtPow W p (m+1) i.1 := by
    have ay : AwayAt A (p • y) := by
      have sy := left.1
      rw [mem_selmerGroup_iff,mem_shafarevichTateGroup_iff] at sy
      exact fun w _ => sy w
    exact (ax.reduce ay a).unramified hi (good _ i.2) le_rfl
  have kv : ordExp p v ≤ d := by
    have kill (l : H) := (pow_nsmul_eq_zero_iff_ordExp_le
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) l) d)
    apply (kill v).mp
    unfold v
    rw [lift_distrib,(kill x).mpr ex,(kill _).mpr h.cap.1,smul_zero,sub_self]
  obtain ⟨b,hb⟩ := fixed_span (hK := hK) h2 fv hw.2.1 uv (un w i hw.1) iw kv
  refine ⟨a-b*c,b,fun r hr => ?_⟩
  have eq : x - (a-b*c) • (p • y) - b • (p • z) = v - b • w := by
    exact lift_normalize _ _ _ _ _ _
  rw [eq,map_sub,map_zsmul]
  rcases Finset.mem_insert.mp hr with rfl | hr
  · rw [hb,sub_self]
  rw [Finset.mem_singleton.mp hr,jw,smul_zero,sub_zero]
  unfold v
  rw [map_sub,map_zsmul,ha,sub_self]

include hK h2 good in
theorem LiftPair.probe (h : LiftPair σ t F i j y z d) (u : FixedProbe σ t F x)
    (ex : ordExp p x ≤ d) : ∃ v, FixedProbe σ t (insert j (insert i F)) v := by
  have hi : i ≠ t := fun e => h.first (Finset.mem_insert.mpr (.inl e))
  have hj : j ≠ t := fun e => h.second (Finset.mem_insert.mpr (.inl e))
  obtain ⟨a,b,zero⟩ := h.clear (hK := hK) h2 (good := good) u.fixed u.away
    (by simpa using hi) (by simpa using hj) ex
  have left := h.left.strict
  have right := h.right.strict
  have aw (v : H) (hv : v ∈ (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1))) :
      AwayAt {t} v := by
    rw [mem_selmerGroup_iff,mem_shafarevichTateGroup_iff] at hv
    exact fun w _ => hv w
  have eq : L t.1 (x - a • (p • y) - b • (p • z)) = L t.1 x := by
    rw [map_sub,map_sub,map_zsmul,map_zsmul,map_nsmul,map_nsmul,h.left.zero,h.right.zero]
    simp
  refine ⟨_,(u.fixed.reduce left.2.1 a).reduce right.2.1 b,
    (u.away.reduce (aw _ left.1) a).reduce (aw _ right.1) b,
    by rw [eq,u.kill],by rw [eq]; exact u.ne,fun r hr => ?_⟩
  simp only [Finset.mem_insert] at hr
  rcases hr with rfl | rfl | hr
  · exact zero _ (by simp)
  · exact zero _ (by simp)
  rw [map_sub,map_sub,map_zsmul,map_zsmul,left.2.2 _ hr,
    right.2.2 _ hr,u.zero _ hr]
  simp

end TauTrack.Corners.InertTwists
