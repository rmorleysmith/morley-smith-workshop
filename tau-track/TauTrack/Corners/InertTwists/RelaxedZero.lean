/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ResidualChild
public import TauTrack.Corners.InertTwists.StrictGain

/-!
# The fixed relaxed group on an exceptional support is zero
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


/-- Relax all the conditions at the primes of the minimal rise at
once. Even this larger group has no nonzero fixed classes. -/
theorem relaxed_zero (hB : B.Finite) (he : ordExp p (κ ∅) = 1)
    {w : Finset P} (children : ResidualChildren pts h2 hρ w b)
    {x : UpperH K W p m} (ax : AwayAt w x) (fx : (∀ g : AbsoluteGaloisGroup ℚ, g ∉ σ.fieldRange.fixingSubgroup →
      galoisConj ℚ K σ W (p^(m+1)) g x = x)) :
    x = 0 := by
  by_contra nx
  have kx := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) x
  obtain ⟨d,ed⟩ := Nat.exists_eq_succ_of_ne_zero ((ordExp_eq_zero_iff kx).not.mpr nx)
  let z := p^d • x
  have ez : ordExp p z = 0+1 := by
    unfold z
    rw [ordExp_nsmul_pow kx,ed]
    omega
  have fz (g : AbsoluteGaloisGroup ℚ) (hg : g ∉ σ.fieldRange.fixingSubgroup) :
      galoisConj ℚ K σ W (p^(m+1)) g z = (1 : ℤ) • z := by
    unfold z
    rw [map_nsmul,fx g hg,one_zsmul]
  obtain ⟨r,hr,hrz⟩ := detect_fixed_bottom pts h2 hρ hB (x := z)
    (fun g hg => by rw [fz g hg,one_zsmul])
  have hr0 : L r.1 (κ ∅) ≠ 0 := (ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule
    (p := p) (N := m+1) _)).not.mp (by rw [hr,he]; decide)
  let y := p^b • κ (insert r w)
  obtain ⟨hrw',old,ay,sing,ky,fy⟩ := children r hr0
  have ay' : AwayAt (insert r w) y := by
    simpa only [one_smul] using ay.mono (Finset.singleton_subset_iff.mpr
      (Finset.mem_insert_self r w)) 1
  have oy : ordExp p y ≤ 0+1 := ordExp_le_of_pow_nsmul (by rw [pow_one]; exact ky)
  have bz : BoundedAt 0 w z := fun i _ =>
    (pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _) _).mpr ((local_le_global i z).trans ez.le)
  obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  obtain ⟨i,hi,-,le⟩ := rise_local hK h2 hρ hg (Nat.zero_le m) hrw' (good _ r.2)
    (δ := 1) (by decide) ez.le oy (fz g hg) (by rw [one_zsmul]; exact fy g hg)
    (ax.mono (Finset.Subset.refl _) (p^d)) ay' bz (hrz.trans ez)
    (by rw [pow_zero,one_smul]; exact sing)
  have hz : L i.1 y = 0 := old i hi
  have := (ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule
    (p := p) (N := m+1) _)).mpr hz
  omega

theorem flat_of_children (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    {w : Finset P} (children : ResidualChildren pts h2 hρ w b) (r : P) :
    ordExp p (κ {r}) ≤ 1 := by
  have hm : MaxThrough (m := m) pts h2 hρ ∅ := by
    intro t ht
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)]
  have hx := child_strict pts h2 hρ hv (δ := -1) (.inl ⟨by simp,rfl⟩) (k := 0) he hm
    (Finset.notMem_empty r)
  have ax := hx.1
  rw [mem_selmerGroup_iff,mem_shafarevichTateGroup_iff] at ax
  exact ordExp_le_of_pow_nsmul (relaxed_zero pts h2 hρ hB he children
    (fun v _ => ax v) (fun g hg => by rw [map_nsmul,singleton_fixed pts h2 hρ hg]))

end TauTrack.Corners.InertTwists
