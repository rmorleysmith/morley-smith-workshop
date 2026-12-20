/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.StrictKernel

/-!
# Two full cyclic factors from a single maximal derivative support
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


theorem strict_coordinates (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} {δ : ℤ} (fs : AtSign s δ) (es : ordExp p (κ s) = k+1)
    (ms : MaxThrough pts h2 hρ s)
    {i r : P} (his : i ∉ s) (hrs : r ∉ s)
    (kill : ∀ x, StrictAt σ s (-δ) x → p^d • x = 0)
    (ei : ordExp p (L r.1 (p^(k+1) • κ (insert i s))) = d)
    (er : ordExp p (L i.1 (p^(k+1) • κ (insert r s))) = d) :
      ∃ e : (ZMod (p^d) × ZMod (p^d)) × strictGroup σ (insert r (insert i s)) (-δ)
        ≃+ strictGroup σ s (-δ), ∀ a c w,
        (e ((a,c),w)).val = a.val • (p^(k+1) • κ (insert i s)) +
          c.val • (p^(k+1) • κ (insert r s)) + w.val := by
  let G := strictGroup σ s (-δ)
  let x : G := ⟨_,child_strict pts h2 hρ hv fs es ms his⟩
  let y : G := ⟨_,child_strict pts h2 hρ hv fs es ms hrs⟩
  let f := strictLoc σ s (-δ) i
  let g := strictLoc σ s (-δ) r
  have hd : -δ * -δ = 1 := by rcases fs with ⟨-,rfl⟩ | ⟨-,rfl⟩ <;> decide
  have diag (j : P) : L j.1 (p^(k+1) • κ (insert j s)) = 0 := by
    rw [map_nsmul]
    exact bounded_through pts h2 hρ ms es (Finset.card_insert_le _ _) j (Finset.mem_insert_self _ _)
  have order (j : P) (v : G) (h : ordExp p (L j.1 v.val) = d) :
      addOrderOf (L j.1 v.val) = p^d := by
    rw [addOrderOf_eq_pow_ordExp (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _),h]
  have : NeZero (p^d) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨e,he⟩ := split_readings (n := p^d) f g (x := x) (y := y)
    (Subtype.ext (kill _ x.property)) (Subtype.ext (kill _ y.property)) (diag i) (diag r)
    (order r x ei) (order i y er)
    (fun u => strict_span (hK := hK) h2 i (good _ i.2) hd y.property er u.property (kill _ u.property))
    (fun u => strict_span (hK := hK) h2 r (good _ r.2) hd x.property ei u.property (kill _ u.property))
  let j := strictKernelEquiv σ s (-δ) i r
  refine ⟨((AddEquiv.refl _).prodCongr j).trans e,fun a c w => ?_⟩
  exact congrArg Subtype.val (he a c (j w))

/-- The two cyclic generators are the scaled children themselves.
The complementary inclusion is the identity on underlying classes. -/
theorem strict_split (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} {δ : ℤ} (fs : AtSign s δ) (es : ordExp p (κ s) = k+1)
    (ms : MaxThrough pts h2 hρ s)
    {z : UpperH K W p m} (hz : StrictAt σ s (-δ) z) (ez : ordExp p z = b+1)
    (kill : ∀ x, StrictAt σ s (-δ) x → p^(b+1) • x = 0) (avoid : Finset P) :
    ∃ i ∉ s ∪ avoid, ∃ r ∉ insert i (s ∪ avoid),
      ordExp p (κ (insert i s)) = k+1+(b+1) ∧
      ordExp p (κ (insert r s)) = k+1+(b+1) ∧
      k+1+(b+1) ≤ ordExp p (κ (insert r (insert i s))) ∧
      ∃ e : (ZMod (p^(b+1)) × ZMod (p^(b+1))) × strictGroup σ (insert r (insert i s)) (-δ)
        ≃+ strictGroup σ s (-δ), ∀ a c w,
        (e ((a,c),w)).val = a.val • (p^(k+1) • κ (insert i s)) +
          c.val • (p^(k+1) • κ (insert r s)) + w.val := by
  obtain ⟨i,hi,r,hr,oi,orr,ei,er⟩ := strict_readings pts h2 hρ hB hv fs es ms hz ez kill avoid
  have his : i ∉ s := fun h => hi (Finset.mem_union_left _ h)
  have hrs : r ∉ s := fun h => hr (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  have coords := strict_coordinates pts h2 hρ hv fs es ms his hrs kill ei er
  have hri : r ∉ insert i s := fun h =>
    hr (Finset.insert_subset_insert i Finset.subset_union_left h)
  have edge := (grow_singular pts h2 hρ hri).1
  rw [map_nsmul,ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule
    (p := p) (N := m+1) _)] at ei
  have rise : k+1+(b+1) ≤ ordExp p (κ (insert r (insert i s))) := by omega
  exact ⟨i,hi,r,hr,oi,orr,rise,coords⟩

end TauTrack.Corners.InertTwists
