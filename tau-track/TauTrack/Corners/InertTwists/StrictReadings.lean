/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.StrictCross
public import TauTrack.Corners.InertTwists.StrictLine

/-!
# Two fresh primes detecting maximal children at each other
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

/-- Start from any top strict class. The first prime detects that class,
the second detects the first child, and reciprocity closes the pair. -/
theorem strict_readings (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} {δ : ℤ} (fs : AtSign s δ) (es : ordExp p (κ s) = k+1)
    (ms : MaxThrough pts h2 hρ s)
    {z : UpperH K W p m} (hz : StrictAt σ s (-δ) z) (ez : ordExp p z = b+1)
    (kill : ∀ x, StrictAt σ s (-δ) x → p^(b+1) • x = 0) (avoid : Finset P) :
    ∃ i ∉ s ∪ avoid, ∃ r ∉ insert i (s ∪ avoid),
      ordExp p (κ (insert i s)) = k+1+(b+1) ∧
      ordExp p (κ (insert r s)) = k+1+(b+1) ∧
      ordExp p (L r.1 (p^(k+1) • κ (insert i s))) = b+1 ∧
      ordExp p (L i.1 (p^(k+1) • κ (insert r s))) = b+1 := by
  have bound : ∀ j ∉ s, ordExp p (κ (insert j s)) ≤ k+1+(b+1) := by
    simpa using (strict_gain pts h2 hρ hB hv fs es ms ∅ (b+1)).mp kill
  obtain ⟨i,hi,-,-,oi⟩ := strict_rise pts h2 hρ hB hv fs es hz ez avoid
  have his : i ∉ s := fun h => hi (Finset.mem_union_left _ h)
  have ei := le_antisymm (bound i his) oi
  have hx := child_strict pts h2 hρ hv fs es ms his
  have ex : ordExp p (p^(k+1) • κ (insert i s)) = b+1 := by
    rw [ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _),ei,
      Nat.add_sub_cancel_left]
  obtain ⟨r,hr,er,hrx,orr⟩ := strict_rise pts h2 hρ hB hv fs es hx ex (insert i avoid)
  rw [Finset.union_insert] at hr
  have hrs : r ∉ s := fun h => hr (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  have hri : r ∉ insert i s := fun h =>
    hr (Finset.insert_subset_insert i Finset.subset_union_left h)
  exact ⟨i,hi,r,hr,ei,le_antisymm (bound r hrs) orr,hrx,
    strict_reverse pts h2 hρ hv fs es ms his hri er ei.le (bound r hrs) hrx⟩

open private bounded_max from TauTrack.Corners.InertTwists.LevelMaximum

omit [W.IsElliptic] [IsTotallyComplex K] in
/-- No finiteness assumption on the group is needed to find its exponent. -/
theorem strict_top {s : Finset P} {δ : ℤ} {x : UpperH K W p m}
    (hx : StrictAt σ s δ x) (nx : x ≠ 0) :
    ∃ b, (∃ z, StrictAt σ s δ z ∧ ordExp p z = b+1) ∧
      ∀ y, StrictAt σ s δ y → p^(b+1) • y = 0 := by
  obtain ⟨z,hz,top⟩ := bounded_max (fun y => ordExp p y)
    {y | StrictAt σ s δ y} x hx (m+1) (fun _ => ordExp_le_zmod (N := m+1) _)
  have nz := (ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) x)).not.mpr nx
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero ((Nat.pos_of_ne_zero nz).trans_le (top x hx)).ne'
  exact ⟨b,⟨z,hz,hb⟩,fun y hy => (pow_nsmul_eq_zero_iff_ordExp_le
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) y) _).mpr ((top y hy).trans hb.le)⟩

end TauTrack.Corners.InertTwists
