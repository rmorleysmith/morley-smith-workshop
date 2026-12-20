/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.NormPeriod
public import TauTrack.Corners.InertTwists.StrictSplit

/-!
# A prescribed child of full period gives a basis of the entire strict kernel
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
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)


local notation "H₀" => deepHeegnerSystem hK hd h2 (Nat.succ_pos m) pts

/-- A full order support leaves no strict group of the other sign. -/
theorem strict_vanish_of_full (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} {δ : ℤ} (fs : AtSign s δ) (es : ordExp p (κ s) = m+1)
    {x : UpperH K W p m} (hx : StrictAt σ s (-δ) x) : x = 0 := by
  have ms : MaxThrough pts h2 hρ s := fun _ _ => (ordExp_le_zmod (N := m+1) _).trans es.ge
  have kill := (strict_gain pts h2 hρ hB hv fs es ms ∅ 0).mpr
    (fun _ _ => ordExp_le_zmod (N := m+1) _)
  simpa only [pow_zero,one_smul] using kill x hx

/-- Keep the first prime. Choose a partner outside an arbitrary
finite set. Both children and the joint extension have full period.
The two scaled children are coordinates on the whole strict group. -/
theorem full_period_split (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} {δ : ℤ} (fs : AtSign s δ) (es : ordExp p (κ s) = k+1)
    (ms : MaxThrough pts h2 hρ s) (gap : k+1+(b+1) = m+1)
    {i : P} (hi : i ∉ s) (moving : ¬ normReturns pts h2 (insert i s) i (p^m))
    (avoid : Finset P) :
    ∃ r ∉ insert i (s ∪ avoid),
      ordExp p (κ (insert r s)) = m+1 ∧ ordExp p (κ (insert r (insert i s))) = m+1 ∧
      ∃ e : (ZMod (p^(b+1)) × ZMod (p^(b+1))) ≃+ strictGroup σ s (-δ), ∀ a c,
        (e (a,c)).val = a.val • (p^(k+1) • κ (insert i s)) +
          c.val • (p^(k+1) • κ (insert r s)) := by
  have cap (t : Finset P) : ordExp p (κ t) ≤ k+1+(b+1) :=
    (ordExp_le_zmod (N := m+1) _).trans gap.ge
  have full := (full_at pts h2 hρ).mpr
    ((norm_period_primitive pts h2 hρ (Finset.mem_insert_self i s)).mp moving)
  have hx := child_strict pts h2 hρ hv fs es ms hi
  have ex : ordExp p (p^(k+1) • κ (insert i s)) = b+1 := by
    rw [ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _),full]
    omega
  obtain ⟨r,hr,er,ei,orr⟩ := strict_rise pts h2 hρ hB hv fs es hx ex (insert i avoid)
  rw [Finset.union_insert] at hr
  have hrs : r ∉ s := fun h => hr (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  have hri : r ∉ insert i s := fun h =>
    hr (Finset.insert_subset_insert i Finset.subset_union_left h)
  have rev := strict_reverse pts h2 hρ hv fs es ms hi hri er (cap _) (cap _) ei
  have kill := (strict_gain pts h2 hρ hB hv fs es ms ∅ (b+1)).mpr (fun j _ => cap _)
  obtain ⟨e,coords⟩ := strict_coordinates pts h2 hρ hv fs es ms hi hrs kill ei rev
  have both : ordExp p (κ (insert r (insert i s))) = m+1 := by
    have edge := (grow_singular pts h2 hρ hri).1
    rw [map_nsmul,ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _)] at ei
    exact le_antisymm (ordExp_le_zmod (N := m+1) _) (by omega)
  have sign := (fs.insert hi).insert hri
  rw [neg_neg] at sign
  let _ : Unique (strictGroup σ (insert r (insert i s)) (-δ)) :=
    { default := 0
      uniq := fun x => Subtype.ext (strict_vanish_of_full pts h2 hρ hB hv sign both x.property) }
  refine ⟨r,hr,(le_antisymm (cap _) orr).trans gap,both,AddEquiv.prodUnique.symm.trans e,?_⟩
  intro a c
  have z := coords a c 0
  rw [AddSubgroup.coe_zero,add_zero] at z
  exact z

end TauTrack.Corners.InertTwists
