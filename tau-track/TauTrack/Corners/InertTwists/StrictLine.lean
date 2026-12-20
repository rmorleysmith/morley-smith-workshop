/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.StrictGain
public import TauTrack.Corners.InertTwists.LocalTraceLine

/-!
# Signed strict Selmer groups and their cyclic local images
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


theorem cyclic_layer {G : Type*} [AddCommGroup G] {p m d : ℕ} [hp : Fact p.Prime]
    {u x y : G} (hu : addOrderOf u = p^(m+1)) (hd : d ≤ m+1)
    (hx : ∃ a : ℕ, x = a • u) (ox : addOrderOf x = p^d)
    (hy : ∃ a : ℕ, y = a • u) (ky : p^d • y = 0) :
    y ∈ AddSubgroup.zmultiples x := by
  have he : p^(m+1) = p^d * p^(m+1-d) := by rw [← pow_add,Nat.add_sub_of_le hd]
  have pos := pow_pos hp.out.pos d
  have kx : p^d • x = 0 := by rw [← ox,addOrderOf_nsmul_eq_zero]
  let A := AddSubgroup.zmultiples (p^(m+1-d) • u)
  have mem (v : G) (hv : ∃ a : ℕ, v = a • u) (kv : p^d • v = 0) : v ∈ A := by
    obtain ⟨a,rfl⟩ := hv
    rw [← mul_smul,← addOrderOf_dvd_iff_nsmul_eq_zero,hu,he] at kv
    obtain ⟨c,hc⟩ := (Nat.mul_dvd_mul_iff_left pos).mp kv
    rw [hc,Nat.mul_comm,mul_smul]
    exact A.nsmul_mem (AddSubgroup.mem_zmultiples _) _
  have dvd : Nat.card A ∣ p^d := by
    unfold A
    rw [Nat.card_zmultiples,addOrderOf_dvd_iff_nsmul_eq_zero,← mul_smul,← he,
      ← addOrderOf_dvd_iff_nsmul_eq_zero,hu]
  have hf : Finite A := Nat.finite_of_card_ne_zero
    (fun h => pos.ne' (zero_dvd_iff.mp (h ▸ dvd)))
  have h : AddSubgroup.zmultiples x = A :=
    AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le_of_mem (mem x hx kx))
      (by rw [Nat.card_zmultiples x,ox]; exact Nat.le_of_dvd pos dvd)
  rw [h]
  exact mem y hy ky

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    {σ : K →ₐ[ℚ] SeparableClosure ℚ} {B : Set (HeightOneSpectrum (𝓞 ℚ))}
    {good : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B → HasGoodReductionAt W v}

local notation "P" => KolyvaginPlacePowAway K W p (m+1) B

variable {b k d : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)


def strictGroup (σ : K →ₐ[ℚ] SeparableClosure ℚ) (s : Finset P) (δ : ℤ) :
    AddSubgroup (UpperH K W p m) where
  carrier := {x | StrictAt σ s δ x}
  zero_mem' := ⟨AddSubgroup.zero_mem _,fun _ _ => by rw [map_zero,smul_zero],
    fun _ _ => map_zero _⟩
  add_mem' := by
    rintro x y ⟨hx,ex,fx⟩ ⟨hy,ey,fy⟩
    exact ⟨AddSubgroup.add_mem _ hx hy,fun g hg => by rw [map_add,ex g hg,ey g hg,zsmul_add],
      fun i hi => by rw [map_add,fx i hi,fy i hi,zero_add]⟩
  neg_mem' := by
    rintro x ⟨hx,ex,fx⟩
    exact ⟨AddSubgroup.neg_mem _ hx,fun g hg => by rw [map_neg,ex g hg,zsmul_neg],
      fun i hi => by rw [map_neg,fx i hi,neg_zero]⟩

def strictLoc (σ : K →ₐ[ℚ] SeparableClosure ℚ) (s : Finset P) (δ : ℤ) (i : P) :=
  (L i.1).toAddMonoidHom.comp (strictGroup σ s δ).subtype

open private local_signed from TauTrack.Corners.InertTwists.SignedRise

include hK in
theorem strict_span (h2 : p ≠ 2) (i : P) (hi : HasGoodReductionAt W i.1.v)
    {s : Finset P} {δ : ℤ} (hd : δ * δ = 1)
    {x y : UpperH K W p m} (hx : StrictAt σ s δ x)
    (ox : ordExp p (L i.1 x) = d) (hy : StrictAt σ s δ y) (ky : p^d • y = 0) :
    L i.1 y ∈ AddSubgroup.zmultiples (L i.1 x) := by
  obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  have : NeZero (p^(m+1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have lag := lagrangianInvolutionDeep_at_kolyvaginPlacePow (M := m+1) (N := m+1)
      h2 (Nat.succ_pos m) le_rfl i.1
  obtain ⟨u,_,_,ho,gen⟩ := lag.cyclic_eigen (δ : ZMod (p^(m+1))) (by rw [← Int.cast_mul,hd,Int.cast_one])
  have span (z : UpperH K W p m) (hz : StrictAt σ s δ z) :
      ∃ a : ℕ, L i.1 z = a • u := by
    have hs := hz.1
    rw [mem_selmerGroup_iff,mem_shafarevichTateGroup_iff] at hs
    have he := local_signed (b := m) (δ := δ) (x := z) hK hg i (hz.2.1 g hg)
    obtain ⟨a,ha⟩ := gen (L i.1 z) ((condition_iff_unramified i.1 hi z).mp (hs _)) he
    exact ⟨a.val,by rw [← Nat.cast_smul_eq_nsmul (ZMod (p^(m+1))), ZMod.natCast_zmod_val,ha]⟩
  exact cyclic_layer (m := m) (d := d) (p := p)
    ((addOrderOf_eq_pow_ordExp (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) u)).trans
      (congrArg (p ^ ·) ho)) (ox.ge.trans (ordExp_le_zmod (p := p) (N := m+1) _))
    (span x hx) (by rw [addOrderOf_eq_pow_ordExp (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _),ox]) (span y hy) (by rw [← map_nsmul,ky,map_zero])

end TauTrack.Corners.InertTwists
