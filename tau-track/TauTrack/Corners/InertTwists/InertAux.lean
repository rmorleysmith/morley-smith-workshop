/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.Auxiliary
public import TauTrack.Corners.InertTwists.ClassObstruction
public import TauTrack.HeegnerBridge.Roots
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber

/-!
# Auxiliary fields with odd class number and prescribed splitting

Choose r ≡ −1 modulo 4M and r ≡ 1 modulo q by CRT and Dirichlet.
The first condition gives the split primes of Auxiliary, and the second
makes −r nonsquare at q. Gauss's genus count gives odd class number,
transported to the chosen model by Tau Ceti's reduced-form count.
-/

@[expose] public section

open NumberField TauCeti TauCeti.Multiquadratic TauCeti.BinaryQuadraticForm
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.GrossPrime TauTrack.GrossZagier.QuadFieldConj
open TauTrack.HeegnerBridge TauTrack.Kolyvagin
open scoped NumberField

namespace TauTrack.Corners.InertTwists

/-- The same auxiliary prime works for every level dividing M, with
the extra local condition for inertness at q. -/
theorem exists_splitAuxiliary_inert {M q : ℕ} [hq : Fact q.Prime] (hM : M ≠ 0)
    (h4 : q % 4 = 3) (hc : M.Coprime q) (X : ℕ) :
    ∃ r > X, r.Prime ∧ r % 4 = 3 ∧ r ≡ 1 [MOD q] ∧
      4 * M ^ 2 < r ∧ 4 * M ∣ r + 1 ∧ SplitAuxiliary M r := by
  have hq4 : Nat.Coprime 4 q := by
    have h2 := Nat.coprime_two_left.mpr (hq.out.odd_of_ne_two (by omega))
    exact h2.mul_left h2
  obtain ⟨u,hu,hv⟩ := Nat.chineseRemainder (hq4.mul_left hc) (4*M - 1) 1
  have hu' : u.Coprime (4*M) := by
    rw [Nat.coprime_iff_gcd_eq_one, hu.gcd_eq, ← Nat.coprime_iff_gcd_eq_one]
    exact (Nat.coprime_self_sub_left (by omega)).mpr (Nat.coprime_one_left _)
  have hv' : u.Coprime q := by
    rw [Nat.coprime_iff_gcd_eq_one, hv.gcd_eq, Nat.gcd_one_left]
  obtain ⟨r,hX,hr,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (max X (4 * M ^ 2))
    (mul_ne_zero (mul_ne_zero (by decide : 4 ≠ (0 : ℕ)) hM) hq.out.ne_zero) (hu'.mul_right hv')
  have hd : 4 * M ∣ r + 1 := by
    have h := ((hmod.of_dvd (dvd_mul_right _ _)).trans hu).add_right 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 4 * M)] at h
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have hr4 : r % 4 = 3 := by
    have : 4 ∣ r + 1 := dvd_trans (dvd_mul_right _ _) hd
    omega
  obtain ⟨hx,hl⟩ := max_lt_iff.mp hX
  exact ⟨r,hx,hr,hr4,(hmod.of_dvd (dvd_mul_left _ _)).trans hv,hl,hd,
    splitAuxiliary_of_dvd hM hr hl hd⟩

variable {K : Type} [Field K] [NumberField K] {r q : ℕ}

/-- The discriminant is −1 modulo q, hence nonsquare there. -/
theorem inert_of_discr_modEq_one [Fact q.Prime] (hK : Module.finrank ℚ K = 2)
    (hD : discr K = -(r : ℤ)) (h4 : q % 4 = 3) (hrq : r ≡ 1 [MOD q]) :
    (Ideal.span {(q : 𝓞 K)}).IsPrime := by
  apply (fundamentalDiscriminantChar_discr_eq_neg_one_iff_isPrime hK q).mp
  rw [← Int.cast_natCast, fundamentalDiscriminantChar_natCast_eq_legendreSym _ (by omega),
    hD, legendreSym.eq_neg_one_iff, Int.cast_neg, Int.cast_natCast,
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hrq, Nat.cast_one, ZMod.exists_sq_eq_neg_one_iff]
  exact not_not.mpr h4

/-- Genus theory and the Artin isomorphism give odd orbit size at conductor one. -/
theorem odd_gal_of_discr_neg_prime (hK : Module.finrank ℚ K = 2)
    (hD : discr K = -(r : ℤ)) (hr : r.Prime) (hr4 : r % 4 = 3) :
    Odd (Nat.card (AbelianGal K (ringClassFieldOf K 1))) := by
  have hn : -(r : ℤ) < 0 := neg_neg_of_pos (by exact_mod_cast hr.pos)
  let : Fact r.Prime := ⟨hr⟩
  let : Fact (¬ IsSquare ((-(r : ℤ)) : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
  have hp := isPrimeDiscriminant_neg_prime hr hr4 rfl
  have hf := hp.isFundamentalDiscr
  rw [Nat.card_congr (AbelianGal.mulEquiv K (ringClassFieldOf K 1)).toEquiv,
    ← Nat.card_congr (ringClassArtinEquiv (intAddMulOrder K 1)).toEquiv,
    card_pic_intAddMulOrder_one, Nat.card_eq_fintype_card, ← NumberField.classNumber,
    classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hD,
    ← classNumber_eq_card_primitiveReducedForms r hf]
  exact odd_classNumber_of_primeDiscriminant hn hf hp

end TauTrack.Corners.InertTwists
