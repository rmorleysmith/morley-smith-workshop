/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.LiftAdjust

/-!
# Repair two singularities while retaining the prescribed local class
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
set_option synthInstance.maxHeartbeats 300000

local notation "L" => locAtPow W p (m+1)

local notation "H" => UpperH K W p m
variable {F : Finset (KolyvaginPlacePowAway K W p (m+1) B)}
    {t i j r : KolyvaginPlacePowAway K W p (m+1) B} {x y z : UpperH K W p m}

open private local_signed from TauTrack.Corners.InertTwists.SignedRise

include hK h2 in
omit [IsTotallyComplex K] in
theorem repair_scalar {g : AbsoluteGaloisGroup ℚ} (hg : g ∉ σ.fieldRange.fixingSubgroup)
    (r : P) (fx : FixedReading σ x) (fy : FixedReading σ y)
    (kx : p • x = 0) (ky : p • L r.1 y = 0)
    (sing : L r.1 y ∉ unramifiedAtPow W p (m+1) r.1) :
    ∃ a : ℤ, L r.1 x - a • L r.1 y ∈ unramifiedAtPow W p (m+1) r.1 := by
  have lag := lagrangianInvolutionDeep_at_kolyvaginPlacePow (M := m+1) (N := m+1)
    h2 (Nat.succ_pos m) le_rfl r.1
  exact singular_residue lag (δ := ((1 : ℤ) : ZMod (p^(m+1)))) (by simp)
    (local_signed (b := m) (δ := 1) (x := x) hK hg r (fx g hg))
    (local_signed (b := m) (δ := 1) (x := y) hK hg r (fy g hg))
    (by rw [← map_nsmul,kx,map_zero]) ky sing

include hK h2 good in
theorem probe_repair (ne : i ≠ j) (fx : FixedReading σ x)
    (ax : AwayAt {t,i,j} x) (kx : p • x = 0) (nx : L t.1 x ≠ 0)
    (hy : SilentLift σ t ∅ i y) (ky : p • L i.1 y = 0)
    (hz : SilentLift σ t ∅ j z) (kz : p • L j.1 z = 0) :
    ∃ v, FixedProbe σ t ∅ v := by
  obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  obtain ⟨a,ha⟩ := repair_scalar (hK := hK) h2 hg i fx hy.fixed kx ky hy.sing
  obtain ⟨b,hb⟩ := repair_scalar (hK := hK) h2 hg j fx hz.fixed kx kz hz.sing
  let v := x - a • y - b • z
  have eq : L t.1 v = L t.1 x := by
    unfold v
    rw [map_sub,map_sub,map_zsmul,map_zsmul,hy.zero,hz.zero]; simp
  have ay : AwayAt {t,i,j} y := hy.away.enlarge (by simp)
  have az : AwayAt {t,i,j} z := hz.away.enlarge (by simp)
  have av : AwayAt {t,i,j} v := (ax.reduce ay a).reduce az b
  refine ⟨v,(fx.reduce hy.fixed a).reduce hz.fixed b,?_,by rw [eq,← map_nsmul,kx,map_zero],
    by rw [eq]; exact nx,by simp⟩
  intro w hw
  by_cases mem : w ∈ Sum.inl '' (↑(({t,i,j} : Finset P).image (fun u => u.1.w)) : Set _)
  · obtain ⟨q,hq,rfl⟩ := mem
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
    apply (condition_iff_unramified r.1 (good _ r.2) v).mpr
    unfold v
    rw [map_sub,map_sub,map_zsmul,map_zsmul]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · exact (hw ⟨_,Finset.mem_image.mpr ⟨r,Finset.mem_singleton_self _,rfl⟩,rfl⟩).elim
    · have un := hz.away.unramified (t := r) (by simpa using ne) (good _ r.2) le_rfl
      exact lift_mem (n := p^(m+1)) (V := LocalH1Pow W p (m+1) r.1) (unramifiedAtPow W p (m+1) r.1) ha un b
    · have un := hy.away.unramified (t := r) (by simpa using ne.symm) (good _ r.2) le_rfl
      rw [sub_right_comm]
      exact lift_mem (n := p^(m+1)) (V := LocalH1Pow W p (m+1) r.1) (unramifiedAtPow W p (m+1) r.1) hb un a
  exact av w mem

end TauTrack.Corners.InertTwists
