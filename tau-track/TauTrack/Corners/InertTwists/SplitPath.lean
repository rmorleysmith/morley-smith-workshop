/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.TerminalSupport

/-!
# Splitting every sharp localization kernel along the derivative chain

Each strict increase gives two cyclic factors with the next kernel as
the actual complementary subgroup. A flat step keeps the same order.
-/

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

inductive SplitPath : Finset P → ℕ → Prop where
  | done (s : Finset P) (h : kernelSize σ s = 1)
      (last : ordExp p (κ s) = m+1) : SplitPath s m
  | next {s : Finset P} {ℓ r : P} {k b : ℕ}
      (hl : ℓ ∉ s) (hr : r ∉ insert ℓ s) (hk : k ≤ b)
      (hz : ordExp p (locAtPow W p (m+1) r.1 (κ s)) = k+1)
      (ho : ordExp p (locAtPow W p (m+1) r.1 (κ (insert ℓ s))) = b+1)
      (he : kernelSize σ s = p^(2*(b-k)) * kernelSize σ (insert r (insert ℓ s)))
      (split : k < b → SplitsPair σ s (insert r (insert ℓ s)) (b-k))
      (tail : SplitPath (insert r (insert ℓ s)) b) : SplitPath s k

omit [IsGalois ℚ K] [IsTotallyComplex K] [W.IsElliptic] in
private theorem squeeze_kernel {u v : ℕ} (h : p^u * v ∣ p^u * p^k) (hl : p^k ∣ v) :
    v = p^k :=
  Nat.dvd_antisymm ((Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos u)).mp h) hl

set_option maxHeartbeats 700000 in
theorem PairChain.split
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} (hs : Even s.card) (C : PairChain pts h2 hρ s k)
    (hkm : k ≤ m) (hc : kernelSize σ s = p^(2*(m-k))) :
    SplitPath pts h2 hρ s k := by
  induction C with
  | @finish k s bound last =>
    have he := (full_at pts h2 hρ).mpr last
    have h : k = m := by omega
    subst k
    exact .done s (by simpa using hc) he
  | @step s ℓ r k b hl hr hk hz ho ox oy hx hy tail ih =>
    have hb := local_order_le r.1 ho
    have hn := next_even hs hl hr
    have ht := PairChain.lower pts h2 hρ hv hn tail
    have hd : p^(2*(b-k)) * kernelSize σ (insert r (insert ℓ s)) ∣ kernelSize σ s := by
      rcases hk.eq_or_lt with rfl | hlt
      · simpa using kernel_shrinks (σ := σ) (show s ⊆ insert r (insert ℓ s) from
          (Finset.subset_insert ℓ s).trans (Finset.subset_insert r _))
      exact (derivative_pair pts h2 hρ hv hs hl hr hlt hz ho ox oy hx hy).1
    have ha : kernelSize σ s = p^(2*(b-k)) * p^(2*(m-b)) := by
      rw [hc, ← pow_add, ← mul_add, show b-k+(m-b) = m-k by omega]
    rw [ha] at hd
    have he := squeeze_kernel hd ht
    have hi := ha.trans (congrArg (p^(2*(b-k)) * ·) he.symm)
    exact .next hl hr hk hz ho hi
      (fun hlt => (derivative_pair pts h2 hρ hv hs hl hr hlt hz ho ox oy hx hy).2 hi)
      (ih hn hb he)


section Family

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
    {E : WeierstrassCurve ℚ} [E.IsElliptic] {A : ℤ}



theorem ReadySource.split_path (D : ReadySource hK hd N q E W) (hc : D.Complete)
    (h : LocalFamily q W A) (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (c : PairChain (m := m) (D.doubled hc σ p (Set.Subset.refl _)) h2 hρ ∅ 0) :
    SplitPath (m := m) (D.doubled hc σ p (Set.Subset.refl _)) h2 hρ ∅ 0 := by
  have C : ChainInput N q E W p m := .mk D hc hu σ h2 hρ c
  have ho := Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two h2)
  apply PairChain.split _ h2 hρ (fun w => h.all_places hK hu _ (ho.pow_right (m+1)) w)
    (by simp) c (Nat.zero_le _)
  rw [kernel_empty,Nat.sub_zero]
  exact (C.exact_primary h h2).1

end Family

end TauTrack.Corners.InertTwists
