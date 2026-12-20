/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ChainInput

/-!
# Detecting every rational Selmer class at one terminal support

Exactness forces the last kernel of the chain to vanish. The same
support carries a primitive derivative point.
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

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A : ℤ}
    {p : ℕ} [hp : Fact p.Prime] {n m : ℕ}


variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    (D : ReadySource hK hd N q E W) (hc : D.Complete)
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)

local notation "T" => D.doubled hc σ p (Set.Subset.refl _)
local notation "P" => KolyvaginPlacePowAway K W p (m+1) D.excluded

theorem ReadySource.chain_of_rule (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {u : Finset P}
    (last : ∀ a, p • a ≠ (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) T).derivativePoint u)
    (rule : ExtensionRule (m := m) T h2 hρ u.card) :
    ChainInput N q E W p m := by
  have hk : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun ha => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (by exact_mod_cast ha))
  obtain ⟨Q,hQ⟩ := hdv
  refine .mk D hc hu σ h2 hρ (chain_from_bottom T h2 hρ D.finite_excluded last rule ?_)
  apply bottom_order T h2 hρ (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk ht)
  exact ⟨(2 : ℤ) • Q, by rw [smul_comm, hQ]⟩

theorem ReadySource.detect_terminal (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K) (c : PairChain (m := m) T h2 hρ ∅ 0) :
    ∃ t : Finset P, Even t.card ∧
      (∀ a, p • a ≠ (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) T).derivativePoint t) ∧
      ∀ x : W.selmerGroup (placeEmb (K := ℚ)) (p^m),
        (∀ i ∈ t, localMap σ i x = 0) → x = 0 := by
  have C : ChainInput N q E W p m := .mk D hc hu σ h2 hρ c
  have ho := Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two h2)
  obtain ⟨t,-,ht,he,hdv⟩ := PairChain.terminal T h2 hρ
    (fun w => h.all_places hK hu _ (ho.pow_right (m+1)) w) (by simp) c
  rw [Nat.sub_zero, kernel_empty, (C.exact_primary h h2).1] at hdv
  have hone : kernelSize σ t = 1 := Nat.eq_one_of_dvd_one
    ((Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos (2*m))).mp (by simpa using hdv))
  let J := jointKernel (I := P) (V := fun t : P => LocalH1Pow W p (m+1) t.1) (localMap σ) t
  have : Subsingleton J := (Nat.card_eq_one_iff_unique.mp hone).1
  refine ⟨t,ht,(full_at T h2 hρ).mp he,fun x hx => ?_⟩
  exact congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : J) 0)

end TauTrack.Corners.InertTwists
