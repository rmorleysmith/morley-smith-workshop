/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.FixedDetection

/-!
# Local reciprocity at a strict rise for either conjugation sign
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

set_option maxHeartbeats 400000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000


variable [IsGalois ℚ K] {σ : K →ₐ[ℚ] SeparableClosure ℚ} {g : AbsoluteGaloisGroup ℚ}

/- The coefficient transport and duality calculation follow
LowerBranches.lower_branch and CrossFull.forward_ne with either sign. -/
theorem lower_signed (hK : Module.finrank ℚ K = 2) (h2 : p ≠ 2)
    (hρ : RhoBarSurjective W p) (hb : b ≤ m) {δ : ℤ}
    {x : UpperH K W p m} {s : Finset P} (ho : ordExp p x ≤ b+1)
    (hf : galoisConj ℚ K σ W (p^(m+1)) g x = δ • x)
    (ha : AwayAt s x) (hx : BoundedAt k s x) :
    ∃ u : UpperH K W p b, h1PowIncl (W⁄K) (Nat.succ_le_succ hb) u = x ∧
      galoisConj ℚ K σ W (p^(b+1)) g u = δ • u ∧ AwayAt s u ∧ BoundedAt k s u := by
  have ht := torsion_over_K_eq_zero hK h2 hρ
  have hz := (pow_nsmul_eq_zero_iff_ordExp_le
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) x) (b+1)).mpr ho
  have he := (show b+1 ≤ m+1 from Nat.succ_le_succ hb)
  obtain ⟨u,hu⟩ := h1PowIncl_surj_of_pow_nsmul_eq_zero (W⁄K) he
    (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.out.ne_zero)).isUnit ht hz
  refine ⟨u,hu,?_,?_,?_⟩
  · apply h1PowIncl_injective_of_torsion_eq_zero (W⁄K) he ht
    rw [← galoisConj_h1PowIncl σ W he g, hu, hf, map_zsmul, hu]
  · exact isSelmerAway_pow_of_h1PowIncl he _ (hu.symm ▸ ha)
  · intro t ht'
    apply h1PowIncl_local_injective he t.1
    rw [map_nsmul, ← lower_loc hb hu t, map_zero]
    exact hx t ht'

omit [W.IsElliptic] in
private theorem local_signed (hK : Module.finrank ℚ K = 2) (hg : g ∉ σ.fieldRange.fixingSubgroup)
    (r : P) {x : UpperH K W p b} {δ : ℤ}
    (hx : galoisConj ℚ K σ W (p^(b+1)) g x = δ • x) :
    localConjAtPow W p (b+1) r.1 (locAtPow W p (b+1) r.1 x) =
      (δ : ZMod (p^(b+1))) • locAtPow W p (b+1) r.1 x := by
  have hf : inertiaDegree (r.1.v.adicCompletion ℚ) (r.1.w.adicCompletion K) ≠ 1 := by
    rw [r.1.isKolyvagin.inertiaDegree_eq]; decide
  have he := torsionRes_galoisConj_frobLift σ r.1.v r.1.w W (p^(b+1)) hK hg hf x
  rw [hx,map_zsmul] at he
  rw [Int.cast_smul_eq_zsmul]
  exact he.symm

omit [W.IsElliptic] [IsGalois ℚ K] in
private theorem signed_ne {n : ℕ} (hn : 1 ≤ n) {V : Type*} [AddCommGroup V] [Module (ZMod (p^n)) V]
    {L : V →ₗ[ZMod (p^n)] V →ₗ[ZMod (p^n)] ZMod (p^n)}
    {τ : V →ₗ[ZMod (p^n)] V} {U : Submodule (ZMod (p^n)) V}
    (h : LagrangianInvolutionDeep p n L τ U) {x y : V} {d : ZMod (p^n)} (hd : d*d=1)
    (hx : x ∈ U) (fx : τ x = d • x) (fy : τ y = d • y) (ho : ordExp p x = n)
    (hs : p^k • y ∉ U) : L (p^k • x) y ≠ 0 := by
  rw [map_nsmul, LinearMap.smul_apply, ← map_nsmul]
  intro hz
  have he := h.ordExp_le_singDiv_of_pairing_eq_zero hd hx fx
    (by rw [map_nsmul,fy,smul_comm (p^k)]) hz
  rw [ho] at he
  change n ≤ n - singOrd p U (p^k • y) at he
  have hh := (pow_nsmul_mem_iff_singOrd_le (p := p) (N := n)
    U (p^k • y) 0).mpr (by omega)
  exact hs (by simpa only [pow_zero, one_smul] using hh)

theorem signed_cross_ne (hK : Module.finrank ℚ K = 2) (h2 : p ≠ 2)
    (hg : g ∉ σ.fieldRange.fixingSubgroup) (hb : b ≤ m) {δ : ℤ} (hd : δ*δ = 1)
    (r : P) {x y : UpperH K W p b}
    (fx : galoisConj ℚ K σ W (p^(b+1)) g x = δ • x)
    (fy : galoisConj ℚ K σ W (p^(b+1)) g y = δ • y)
    (hu : locAtPow W p (b+1) r.1 x ∈ unramifiedAtPow W p (b+1) r.1)
    (ho : ordExp p (locAtPow W p (b+1) r.1 x) = b+1)
    (hs : p^k • locAtPow W p (b+1) r.1 y ∉ unramifiedAtPow W p (b+1) r.1) :
    crossTerm (p^k • x) y r ≠ 0 := by
  unfold crossTerm
  rw [map_nsmul]
  have hδ : (δ : ZMod (p^(b+1))) * δ = 1 := by rw [← Int.cast_mul, hd, Int.cast_one]
  exact signed_ne (k := k) (n := b+1) (V := LocalH1Pow W p (b+1) r.1)
    (x := locAtPow W p (b+1) r.1 x) (y := locAtPow W p (b+1) r.1 y)
    (Nat.succ_pos b) (lagrangianInvolutionDeep_at_kolyvaginPlacePow (M := b+1) (N := m+1)
      h2 (Nat.succ_pos b) (Nat.succ_le_succ hb) r.1) hδ hu (local_signed (b := b) (δ := δ) (x := x) hK hg r fx) (local_signed (b := b) (δ := δ) (x := y) hK hg r fy) ho hs

end TauTrack.Corners.InertTwists
