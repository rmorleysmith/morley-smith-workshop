/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RepeatPrimitive

/-!
# Reciprocity on two unrelated supports

At lowered depth b+1, a cross term between a small localization
and an element of non-full order vanishes. This works with either
argument small. The prime accounting extends OldPrimes.shared_reciprocity.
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


variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve ℚ}
    [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime] {m b k : ℕ}
    {B : Set (HeightOneSpectrum (𝓞 ℚ))}

local notation "P" => KolyvaginPlacePowAway K W p (m+1) B

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000


open private pairing_eq bilinear_zero from TauTrack.Corners.InertTwists.OldPrimes

omit [W.IsElliptic] [Fact p.Prime] in
private theorem left_divisible {V : Type*} [AddCommGroup V] [Module (ZMod (p^(b+1))) V]
    (L : V →ₗ[ZMod (p^(b+1))] V →ₗ[ZMod (p^(b+1))] ZMod (p^(b+1)))
    {x y : V} (hx : ∃ u, p • u = x) (hy : p • y = 0) : L x y = 0 := by
  obtain ⟨u,rfl⟩ := hx
  rw [map_nsmul, LinearMap.smul_apply, ← map_nsmul, hy, map_zero]

private theorem term_left (hb : b ≤ m) {x y : UpperH K W p b} (i : P)
    (hx : p^(k+1) • locAtPow W p (b+1) i.1 x = 0)
    (hy : p^b • locAtPow W p (b+1) i.1 y = 0) : crossTerm (p^k • x) y i = 0 := by
  unfold crossTerm
  rw [map_nsmul]
  apply bilinear_zero _ (scaled_zero hx)
  exact small_local_divisible (M := b) (i.1.ofLe (Nat.succ_le_succ hb)) rfl
    (v := locAtPow W p (b+1) i.1 y) hy

private theorem term_right (hb : b ≤ m) {x y : UpperH K W p b} (i : P)
    (hx : p^b • locAtPow W p (b+1) i.1 x = 0)
    (hy : p^(k+1) • locAtPow W p (b+1) i.1 y = 0) : crossTerm (p^k • x) y i = 0 := by
  unfold crossTerm
  rw [map_nsmul, map_nsmul, LinearMap.smul_apply, ← map_nsmul]
  apply left_divisible _ _ (scaled_zero hy)
  exact small_local_divisible (M := b) (i.1.ofLe (Nat.succ_le_succ hb)) rfl
    (v := locAtPow W p (b+1) i.1 x) hx

/-- If y falls short of full order, a nonzero term at r must be paid
for at a prime in s outside t. Both local orders there are forced. -/
theorem exchange_term (hb : b ≤ m) {s t : Finset P} {r : P}
    (hr : r ∉ s ∪ t) {x y : UpperH K W p b}
    (hax : AwayAt t x) (hay : AwayAt (insert r s) y)
    (hx : BoundedAt k t x) (hy : BoundedAt k (insert r s) y)
    (hsmall : p^b • y = 0) (hne : crossTerm (p^k • x) y r ≠ 0) :
    ∃ i ∈ s, i ∉ t ∧ p^b • locAtPow W p (b+1) i.1 x ≠ 0 ∧
      p^k • locAtPow W p (b+1) i.1 y ≠ 0 := by
  let u := insert r (s ∪ t)
  have ax := hax.mono (show t ⊆ u from
    (Finset.subset_union_right.trans (Finset.subset_insert _ _))) (p^k)
  have ay : AwayAt u y := by
    simpa only [one_smul] using hay.mono
      (show insert r s ⊆ u from Finset.insert_subset_insert r Finset.subset_union_left) 1
  have e := sum_localTateWeilPairing_pow_eq_zero_of_isSelmerAway (E := W⁄K)
    (pow_ne_zero (b+1) hp.out.ne_zero) (fun v => localization v)
    (u.image (fun u => u.1.w)) (a := y) (b := p^k • x) ay ax
  rw [Finset.sum_image (fun a _ d _ h => Subtype.ext (KolyvaginPlacePow.w_injective h))] at e
  have E : ∑ u ∈ u, crossTerm (p^k • x) y u = 0 :=
    (Finset.sum_congr rfl fun u _ => pairing_eq W u.1 (p^k • x) y).trans e
  unfold u at E
  rw [Finset.sum_insert hr] at E
  have h : ∃ i ∈ s ∪ t, crossTerm (p^k • x) y i ≠ 0 := by
    by_contra! hz
    rw [Finset.sum_eq_zero hz, add_zero] at E
    exact hne E
  obtain ⟨i,hi,hc⟩ := h
  have hit : i ∉ t := fun ht => hc (term_left hb i (hx i ht) (by rw [← map_nsmul,hsmall,map_zero]))
  have his := (Finset.mem_union.mp hi).resolve_right hit
  refine ⟨i,his,hit,fun h => hc (term_right hb i h (hy i (Finset.mem_insert_of_mem his))),?_⟩
  intro hz
  apply hc
  unfold crossTerm
  rw [map_nsmul, map_nsmul, LinearMap.smul_apply, ← map_nsmul, hz, map_zero]

end TauTrack.Corners.InertTwists
