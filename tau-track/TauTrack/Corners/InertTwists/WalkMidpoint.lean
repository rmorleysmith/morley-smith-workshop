/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.KernelMidpoint

/-!
# The geometric mean at every step of a sharp walk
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

variable {b k : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000


def MidpointAt (s v : Finset P) : Prop :=
  ∃ ℓ r : P, ℓ ∉ s ∧ r ∉ insert ℓ s ∧ v = insert r (insert ℓ s) ∧
    KernelMidpoint σ s ℓ r (ordExp p (κ v) - ordExp p (κ s))

/-- The tail lower bound forces sharpness at the current step,
as in SplitPath.PairChain.split. Keep both one-prime kernels. -/
theorem midpoint_step
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s v avoid : Finset P} (hs : EvenMaximum pts h2 hρ avoid s)
    (step : MaxPair pts h2 hρ s v) (es : ordExp p (κ s) = k+1)
    (ev : ordExp p (κ v) = b+1) (tail : PairChain pts h2 hρ v b)
    (hc : kernelSize σ s = p^(2*(m-k))) :
    kernelSize σ v = p^(2*(m-b)) ∧ MidpointAt pts h2 hρ s v := by
  obtain ⟨-,hs,hm,-⟩ := hs
  obtain ⟨ℓ,r,⟨hl,hmax⟩,hr,rfl,hz,ho⟩ := step
  have hr' : r ∉ s := fun h => hr (Finset.mem_insert_of_mem h)
  have hcard : (insert r (insert ℓ s)).card = s.card+2 := by
    rw [Finset.card_insert_of_notMem hr,Finset.card_insert_of_notMem hl]
  have ox := (ho.symm.le.trans (grow_singular pts h2 hρ hr).1).trans ev.le
  have ex := le_antisymm ox (ev.symm.le.trans (hmax _ hcard.le))
  have oy := (hmax (insert r s) (by rw [Finset.card_insert_of_notMem hr']; omega)).trans ox
  have hk := Nat.succ_le_succ_iff.mp (es.symm.le.trans ((hmax s (by omega)).trans ox))
  have hb := local_order_le r.1 (ho.trans ex)
  have hx := max_support pts h2 hρ hm ℓ hl
  have hy := max_support pts h2 hρ hm r hr'
  rw [es] at hx hy
  have ht := PairChain.lower pts h2 hρ hv (next_even hs hl hr) tail
  have hd : p^(2*(b-k)) * kernelSize σ (insert r (insert ℓ s)) ∣ kernelSize σ s := by
    rcases hk.eq_or_lt with rfl | hlt
    · simpa using kernel_shrinks (σ := σ) (show s ⊆ insert r (insert ℓ s) from
        (Finset.subset_insert ℓ s).trans (Finset.subset_insert r _))
    exact (derivative_pair pts h2 hρ hv hs hl hr hlt (hz.trans es) (ho.trans ex) ox oy hx hy).1
  have ha : kernelSize σ s = p^(2*(b-k)) * p^(2*(m-b)) := by
    rw [hc, ← pow_add, ← mul_add, show b-k+(m-b) = m-k by omega]
  rw [ha] at hd
  have he := Nat.dvd_antisymm ((Nat.mul_dvd_mul_iff_left
    (pow_pos hp.out.pos (2*(b-k)))).mp hd) ht
  refine ⟨he,ℓ,r,hl,hr,rfl,?_⟩
  rw [ev,es,Nat.add_sub_add_right]
  exact derivative_midpoint pts h2 hρ hv hs hl hr hk (hz.trans es) (ho.trans ex) ox oy hx hy
    (ha.trans (congrArg (p^(2*(b-k)) * ·) he.symm))

theorem walk_midpoints
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {u avoid : Finset P} (hu : ordExp p (κ u) = m+1)
    (f : ℕ → Finset P) (walk : ∀ n, (f n).card = 2*n ∧
      EvenMaximum pts h2 hρ avoid (f n) ∧ MaxPair pts h2 hρ (f n) (f (n+1)))
    (hf : f 0 = ∅) (he : ordExp p (κ ∅) = 1) (sharp : selmerSize W (p^m) = p^(2*m))
    (n : ℕ) :
    kernelSize σ (f n) = p^(2*(m+1-ordExp p (κ (f n)))) ∧ MidpointAt pts h2 hρ (f n) (f (n+1)) := by
  have next (i : ℕ) (hc : kernelSize σ (f i) = p^(2*(m+1-ordExp p (κ (f i))))) :
      kernelSize σ (f (i+1)) = p^(2*(m+1-ordExp p (κ (f (i+1))))) ∧
        MidpointAt pts h2 hρ (f i) (f (i+1)) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (walk i).2.1.2.2.2.ne'
    obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (walk (i+1)).2.1.2.2.2.ne'
    rw [hk,Nat.add_sub_add_right] at hc
    rw [hb,Nat.add_sub_add_right]
    exact midpoint_step pts h2 hρ hv (walk i).2.1 (walk i).2.2 hk hb
      (walk_to_chain pts h2 hρ hu f walk (i+1) hb) hc
  have hc : kernelSize σ (f n) = p^(2*(m+1-ordExp p (κ (f n)))) := by
    induction n with
    | zero => rw [hf,kernel_empty,he,Nat.add_sub_cancel,sharp]
    | succ n ih => exact (next n ih).1
  exact ⟨hc,(next n hc).2⟩

end TauTrack.Corners.InertTwists
