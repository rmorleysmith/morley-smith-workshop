/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.OldPrimes

/-!
# The cross localization has full order after lowering coefficients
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

variable [IsGalois ℚ K] {σ : K →ₐ[ℚ] SeparableClosure ℚ} {g : AbsoluteGaloisGroup ℚ}

omit [W.IsElliptic] [IsGalois ℚ K] in
theorem AwayAt.unramified {s : Finset P} {t : P} {x : UpperH K W p b}
    (h : AwayAt s x) (ht : t ∉ s) (hg : HasGoodReductionAt W t.1.v) (hb : b ≤ m) :
    locAtPow W p (b+1) t.1 x ∈ unramifiedAtPow W p (b+1) t.1 := by
  apply (condition_iff_unramified (t.1.ofLe (Nat.succ_le_succ hb)) hg x).mp
  apply h
  rintro ⟨w,hw,he⟩
  have hw' := Sum.inl.inj he
  subst w
  obtain ⟨a,ha,e⟩ := Finset.mem_image.mp hw
  exact ht ((show a = t from Subtype.ext (KolyvaginPlacePow.w_injective e)) ▸ ha)

omit [W.IsElliptic] in
private theorem fixed_deeper (hK : Module.finrank ℚ K = 2) (hg : g ∉ σ.fieldRange.fixingSubgroup)
    (ℓ : KolyvaginPlacePow K W p (m+1)) {x : UpperH K W p b}
    (hx : galoisConj ℚ K σ W (p^(b+1)) g x = x) :
    localConjAtPow W p (b+1) ℓ (locAtPow W p (b+1) ℓ x) =
      locAtPow W p (b+1) ℓ x := by
  have hf : inertiaDegree (ℓ.v.adicCompletion ℚ) (ℓ.w.adicCompletion K) ≠ 1 := by
    rw [ℓ.isKolyvagin.inertiaDegree_eq]; decide
  have he := torsionRes_galoisConj_frobLift σ ℓ.v ℓ.w W (p^(b+1)) hK hg hf x
  rw [hx] at he
  exact he.symm


omit [W.IsElliptic] [IsGalois ℚ K] in
private theorem pair_ne {n : ℕ} (hn : 1 ≤ n) {V : Type*} [AddCommGroup V] [Module (ZMod (p^n)) V]
    {L : V →ₗ[ZMod (p^n)] V →ₗ[ZMod (p^n)] ZMod (p^n)}
    {τ : V →ₗ[ZMod (p^n)] V} {U : Submodule (ZMod (p^n)) V}
    (h : LagrangianInvolutionDeep p n L τ U) {x y : V}
    (hx : x ∈ U) (fx : τ x = x) (fy : τ y = y) (ho : ordExp p x = n)
    (hs : p^k • y ∉ U) : L (p^k • x) y ≠ 0 := by
  rw [map_nsmul, LinearMap.smul_apply, ← map_nsmul]
  intro hz
  have he := h.ordExp_le_singDiv_of_pairing_eq_zero (δ := 1) (by simp) hx
    (by rw [one_smul]; exact fx) (by rw [one_smul,map_nsmul,fy]) hz
  rw [ho] at he
  change n ≤ n - singOrd p U (p^k • y) at he
  have hh := (pow_nsmul_mem_iff_singOrd_le (p := p) (N := n)
    U (p^k • y) 0).mpr (by omega)
  exact hs (by simpa only [pow_zero, one_smul] using hh)

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

private theorem forward_ne {n N : ℕ} (h2 : p ≠ 2) (hn : 1 ≤ n) (h : n ≤ N)
    (r : KolyvaginPlacePow K W p N)
    {x y : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p^n))}
    (hu : locAtPow W p n r x ∈ unramifiedAtPow W p n r)
    (fx : localConjAtPow W p n r (locAtPow W p n r x) = locAtPow W p n r x)
    (fy : localConjAtPow W p n r (locAtPow W p n r y) = locAtPow W p n r y)
    (ho : ordExp p (locAtPow W p n r x) = n)
    (hs : p^k • locAtPow W p n r y ∉ unramifiedAtPow W p n r) :
    localPairingAtPow W p n r (locAtPow W p n r (p^k • x)) (locAtPow W p n r y) ≠ 0 := by
  rw [map_nsmul]
  exact pair_ne hn (lagrangianInvolutionDeep_at_kolyvaginPlacePow h2 hn h r) hu fx fy ho hs

private theorem back_order {N : ℕ} (h2 : p ≠ 2) (h : b+1 ≤ N)
    (r : KolyvaginPlacePow K W p N)
    {x y : UpperH K W p b}
    (hx : p^(k+1) • locAtPow W p (b+1) r x = 0)
    (hu : locAtPow W p (b+1) r y ∈ unramifiedAtPow W p (b+1) r)
    (fy : localConjAtPow W p (b+1) r (locAtPow W p (b+1) r y) = locAtPow W p (b+1) r y)
    (hn : localPairingAtPow W p (b+1) r (locAtPow W p (b+1) r (p^k • x))
      (locAtPow W p (b+1) r y) ≠ 0) : ordExp p (locAtPow W p (b+1) r y) = b+1 := by
  rw [map_nsmul] at hn
  exact left_primitive (m := b) (V := LocalH1Pow W p (b+1) r) (x := p^k • locAtPow W p (b+1) r x)
    (y := locAtPow W p (b+1) r y)
    (lagrangianInvolutionDeep_at_kolyvaginPlacePow h2 (show 1 ≤ b+1 from Nat.succ_pos b) h r)
    (scaled_zero hx) hu fy hn

theorem cross_full (hK : Module.finrank ℚ K = 2) (h2 : p ≠ 2)
    (hg : g ∉ σ.fieldRange.fixingSubgroup) (hb : b ≤ m) (hk : k < b)
    {s : Finset P} {ℓ r : P} (hl : ℓ ∉ s) (hr : r ∉ insert ℓ s)
    (gl : HasGoodReductionAt W ℓ.1.v) (gr : HasGoodReductionAt W r.1.v)
    {x y : UpperH K W p b}
    (fx : galoisConj ℚ K σ W (p^(b+1)) g x = x)
    (fy : galoisConj ℚ K σ W (p^(b+1)) g y = y)
    (ax : AwayAt (insert ℓ s) x) (ay : AwayAt (insert r s) y)
    (hx : BoundedAt k (insert ℓ s) x) (hy : BoundedAt k (insert r s) y)
    (ho : ordExp p (locAtPow W p (b+1) r.1 x) = b+1)
    (hs : p^k • locAtPow W p (b+1) r.1 y ∉ unramifiedAtPow W p (b+1) r.1) :
    ordExp p (locAtPow W p (b+1) ℓ.1 y) = b+1 := by
  have hu := ax.unramified hr gr hb
  have hv := ay.unramified (t := ℓ) (by simp at hr; simp [hl, Ne.symm hr.1]) gl hb
  have hbm : b+1 ≤ m+1 := Nat.succ_le_succ hb
  have hn : crossTerm (p^k • x) y r ≠ 0 :=
    forward_ne (n := b+1) (N := m+1) (k := k) h2 (show 1 ≤ b+1 from Nat.succ_pos b) hbm r.1 (x := x) (y := y) hu
      (fixed_deeper hK hg r.1 fx) (fixed_deeper hK hg r.1 fy) ho hs
  have e := shared_reciprocity hb hk hl hr ax ay
    (fun t ht => hx t (Finset.mem_insert_of_mem ht))
    (fun t ht => hy t (Finset.mem_insert_of_mem ht))
  have hn' : crossTerm (p^k • x) y ℓ ≠ 0 := fun h => hn (by rwa [h,add_zero] at e)
  exact back_order (N := m+1) (b := b) (k := k) h2 hbm ℓ.1 (x := x) (y := y)
    (hx ℓ (Finset.mem_insert_self _ _)) hv (fixed_deeper hK hg ℓ.1 fy) hn'

end TauTrack.Corners.InertTwists
