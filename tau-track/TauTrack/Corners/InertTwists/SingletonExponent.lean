/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.LowerMatching

/-!
# The exponent detected by a first derivative

The descended multiple alone forces a large exponent. This records a
restriction on the use of singletons when the target is a higher power.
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

theorem SingletonInput.dvd_exponent (S : SingletonInput N q E W p m)
    (h : LocalFamily q W A) : p^m ∣ AddMonoid.exponent W.sha := by
  cases S with
  | @mk K _ _ _ _ hK hd D hc hu σ h2 hρ ℓ _ hpnt hloc =>
    let pts := D.doubled hc σ p (Set.Subset.refl _)
    let x := ringClassKappa pts h2 hρ {ℓ}
    have hx : p^m • x ≠ 0 := (ring_primitive_iff pts h2 hρ {ℓ}).mpr hpnt
    obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
    have ho := hp.out.odd_of_ne_two h2
    have ha := singleton_away pts h2 hρ
      (fun w => h.all_places hK hu _ ((Nat.coprime_two_left.mpr ho).pow_right (m+1)) w) ℓ
    have hs : p • x ∈ (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1)) :=
      singleton_selmer ℓ.1 (D.goodAt D.subset_excluded _ ℓ.2) ha (by rw [hloc]; exact Submodule.zero_mem _)
    obtain ⟨a,he⟩ := lift_fixed_multiple hK h2 hρ hg (singleton_fixed pts h2 hρ hg ℓ) hs
    let e := oddSelmerEquiv h.points (show Odd (p^m) from ho.pow)
    have hk : AddMonoid.exponent W.sha • a = 0 := by
      apply e.injective
      rw [map_nsmul, map_zero]
      exact Subtype.ext (AddMonoid.exponent_nsmul_eq_zero (e a : W.sha))
    have hd : addOrderOf (p • x) ∣ AddMonoid.exponent W.sha :=
      addOrderOf_dvd_of_nsmul_eq_zero (by rw [← he, ← map_nsmul, hk, map_zero])
    have hz := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) x
    have ht := (pow_nsmul_eq_zero_iff_ordExp_le hz m).not.mp hx
    have := ordExp_le_of_pow_nsmul hz
    have hm := ordExp_nsmul_pow hz 1
    rw [pow_one, show ordExp p x = m+1 by omega, Nat.add_sub_cancel] at hm
    rwa [addOrderOf_eq_pow_ordExp
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) (p • x)), hm] at hd

theorem FirstDerivatives.dvd_exponent (S : FirstDerivatives N q E W A)
    (H : TraceResult N q E W A) : (A/2).natAbs ∣ AddMonoid.exponent W.sha := by
  have hn : (A/2).natAbs ≠ 0 := by have := H.mod_four; omega
  have he : AddMonoid.exponent W.sha ≠ 0 := by obtain ⟨k,hk⟩ := H.odd_exponent; omega
  rw [← Nat.factorization_prime_le_iff_dvd hn he]
  intro p hp
  by_cases hd : p ∣ (A/2).natAbs
  · have h2 : p ≠ 2 := by
      rintro rfl
      have := H.mod_four
      omega
    let : Fact p.Prime := ⟨hp⟩
    exact (hp.pow_dvd_iff_le_factorization he).mp ((S p h2 hd).dvd_exponent H.toLocalFamily)
  rw [Nat.factorization_eq_zero_of_not_dvd hd]
  exact Nat.zero_le _

theorem FirstDerivatives.exponent_eq (S : FirstDerivatives N q E W A)
    (H : TraceResult N q E W A) (hr : 2*(A/2) ∈ traceLattice N q E W) :
    AddMonoid.exponent W.sha = (A/2).natAbs :=
  Nat.dvd_antisymm (H.exponent_dvd_half hr) (S.dvd_exponent H)

end TauTrack.Corners.InertTwists
