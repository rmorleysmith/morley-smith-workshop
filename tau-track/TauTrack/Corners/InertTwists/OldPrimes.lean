/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SmallLocal

/-!
# Reciprocity at a shared even index

After scaling by p^k, the old support drops out of the reciprocity sum.
Both new branches can have nonzero localizations at these primes.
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

def AwayAt (s : Finset P) (x : UpperH K W p b) : Prop :=
  IsSelmerAway (W⁄K) (p^(b+1)) (s.image (fun t => t.1.w) : Finset _) x

def BoundedAt (k : ℕ) (s : Finset P) (x : UpperH K W p b) : Prop :=
  ∀ t ∈ s, p^(k+1) • locAtPow W p (b+1) t.1 x = 0

def crossTerm (x y : UpperH K W p b) (t : P) : ZMod (p^(b+1)) :=
  localPairingAtPow W p (b+1) t.1
    (locAtPow W p (b+1) t.1 x) (locAtPow W p (b+1) t.1 y)

omit [W.IsElliptic] [Fact p.Prime] in
theorem scaled_zero {V : Type*} [AddCommGroup V] {v : V} (h : p^(k+1) • v = 0) :
    p • (p^k • v) = 0 := by rwa [← mul_smul, ← pow_succ']

omit [W.IsElliptic] [Fact p.Prime] in
private theorem bilinear_zero {V : Type*} [AddCommGroup V] [Module (ZMod (p^(b+1))) V]
    (L : V →ₗ[ZMod (p^(b+1))] V →ₗ[ZMod (p^(b+1))] ZMod (p^(b+1)))
    {x y : V} (hx : p • x = 0) (hy : ∃ u, p • u = y) : L x y = 0 := by
  obtain ⟨u,rfl⟩ := hy
  rw [map_nsmul, ← LinearMap.smul_apply, ← map_nsmul, hx, map_zero, LinearMap.zero_apply]

set_option maxHeartbeats 700000 in
private theorem old_term (hb : b ≤ m) (hk : k < b) {s : Finset P}
    {x y : UpperH K W p b} (hx : BoundedAt k s x) (hy : BoundedAt k s y)
    (t : P) (ht : t ∈ s) : crossTerm (p^k • x) y t = 0 := by
  have hv := hy t ht
  have hz : p^b • locAtPow W p (b+1) t.1 y = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp
      ((addOrderOf_dvd_of_nsmul_eq_zero hv).trans (pow_dvd_pow _ hk))
  unfold crossTerm
  rw [map_nsmul]
  apply bilinear_zero _ (scaled_zero (hx t ht))
  exact small_local_divisible (M := b) (t.1.ofLe (Nat.succ_le_succ hb)) rfl
    (v := locAtPow W p (b+1) t.1 y) hz

omit [W.IsElliptic] in
theorem AwayAt.mono {x : UpperH K W p b} {s t : Finset P} (h : AwayAt s x)
    (hs : s ⊆ t) (d : ℕ) : AwayAt t (d • x) := by
  intro v hv
  have hz := h v (by
    rintro ⟨w,hw,rfl⟩
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
    exact hv ⟨q.1.w,Finset.mem_image.mpr ⟨q,hs hq,rfl⟩,rfl⟩)
  unfold toPointH1 at hz ⊢
  rw [map_nsmul, map_nsmul, hz, nsmul_zero]

private theorem pairing_eq (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {M N : ℕ} (ℓ : KolyvaginPlacePow K W p N)
    (c κ' : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ M))) :
    localPairingAtPow W p M ℓ (locAtPow W p M ℓ c) (locAtPow W p M ℓ κ') =
      ((W⁄K)⁄(ℓ.w.adicCompletion K)).localTateWeilPairing (p ^ M)
        (Nat.cast_ne_zero.2 (pow_ne_zero M hp.out.ne_zero)).isUnit
        ((W⁄K).torsionRes (localization ℓ.w) (p ^ M) κ')
        ((W⁄K).torsionRes (localization ℓ.w) (p ^ M) c) :=
  rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 450000 in
theorem shared_reciprocity (hb : b ≤ m) (hk : k < b)
    {s : Finset P} {ℓ r : P} (hl : ℓ ∉ s) (hr : r ∉ insert ℓ s)
    {x y : UpperH K W p b}
    (hax : AwayAt (insert ℓ s) x) (hay : AwayAt (insert r s) y)
    (hx : BoundedAt k s x) (hy : BoundedAt k s y) :
    crossTerm (p^k • x) y r + crossTerm (p^k • x) y ℓ = 0 := by
  let t := insert r (insert ℓ s)
  have ax := hax.mono (Finset.subset_insert r _) (p^k)
  have ay : AwayAt t y := by
    simpa only [one_smul] using hay.mono
      (show insert r s ⊆ t by unfold t; exact Finset.insert_subset_insert r (Finset.subset_insert _ _)) 1
  have e := sum_localTateWeilPairing_pow_eq_zero_of_isSelmerAway (E := W⁄K)
    (pow_ne_zero (b+1) hp.out.ne_zero) (fun v => localization v)
    (t.image (fun u => u.1.w)) (a := y) (b := p^k • x) ay ax
  rw [Finset.sum_image (fun a _ d _ h => Subtype.ext (KolyvaginPlacePow.w_injective h))] at e
  have E : ∑ u ∈ t, crossTerm (p^k • x) y u = 0 :=
    (Finset.sum_congr rfl fun u _ => pairing_eq W u.1 (p^k • x) y).trans e
  unfold t at E
  rwa [Finset.sum_insert hr, Finset.sum_insert hl, Finset.sum_eq_zero
    (old_term hb hk hx hy), add_zero] at E

end TauTrack.Corners.InertTwists
