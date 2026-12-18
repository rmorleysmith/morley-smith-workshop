/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.Auxiliary
import TauTrack.Corners.InertTwists.GlobalInput
import TauTrack.Corners.InertTwists.Simultaneous
import TauTrack.Corners.InertTwists.TauScaling

/-!
# One prime progression for splitting and coefficient scaling

The discriminants −r and −q play different roles. Primes dividing the
chosen modulus split at −r. The prime r itself is inert at −q. The same
choice of r preserves the ideal counts exactly and the Hecke coefficients
at the indicated congruence precision. No equality of Heegner traces is used.
-/

open WeierstrassCurve NumberField IsDedekindDomain TauTrack.Kolyvagin
open TauTrack.GrossZagier.RankinSelbergOne TauTrack.S75.TwistFricke
open scoped NumberField

namespace TauTrack.Corners.InertTwists

variable {q r : ℕ} [hq : Fact q.Prime]

/-- For any field obtained from r, all odd descent conditions hold
simultaneously for every curve carrying OddLocal at q. -/
theorem OddLocal.at_auxiliary {W : WeierstrassCurve ℚ} (h : OddLocal W q)
    (hd : q ∣ r+1) {K : Type} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (hD : discr K = -(r : ℤ)) (m : ℕ) (hm : Nat.Coprime 2 m) (w : HeightOneSpectrum (𝓞 K)) :
    DescentClassesVanishAt W m w := by
  apply h hK _ m hm w
  rw [hD, dvd_neg, Int.natCast_dvd_natCast]
  exact fun hr ↦ hq.out.not_dvd_one ((Nat.dvd_add_right hr).mp hd)

private theorem inert_at_twist (h4 : q % 4 = 3) (hd : q ∣ r+1)
    (hf : Int.IsFundamentalDiscr (-(q : ℤ))) :
    chiD hf (r : ZMod (-(q : ℤ)).natAbs) = -1 := by
  have he : (r : ZMod q) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff (r+1) q).mpr hd
  apply chi_inert h4
  rw [he]
  exact TauTrack.CongruentDescent.not_isSquare_neg_one_of_mod_four h4

/-- M may contain any number of levels and any prime powers. For instance,
take M = 11·17·19·73·89·113·q². -/
theorem exists_common_scale (h4 : q % 4 = 3) (hf : Int.IsFundamentalDiscr (-(q : ℤ)))
    {M : ℕ} (hM : M ≠ 0) (X : ℕ) :
    ∃ r > X, r.Prime ∧ 60*q*M ∣ r+1 ∧ SplitAuxiliary (15*q*M) r ∧
      (∀ j m : ℕ, rK hf ((r^2)^j*m) = rK hf m) ∧
      (∀ j m : ℕ, ramanujanTau ((r^2)^j*m) ≡ ramanujanTau m [ZMOD 60]) ∧
      (∀ {W : WeierstrassCurve ℚ} {N : ℕ} {t : ℤ}, MatchesTau W N t →
        N ∣ M → t ∣ 60 → ∀ j m : ℕ, m ≠ 0 →
          W.LFunction ((r^2)^j*m) ≡ W.LFunction m [ZMOD t]) := by
  obtain ⟨r,hX,hr,_,hd,hs⟩ := exists_splitAuxiliary
    (M := 15*q*M) (by have := hq.out.ne_zero; positivity) X
  rw [show 4*(15*q*M) = 60*q*M by ring] at hd
  have hq' : q ∣ r+1 := (dvd_mul_of_dvd_left (dvd_mul_left q 60) M).trans hd
  have h60 : 60 ∣ r+1 := (dvd_mul_of_dvd_left (dvd_mul_right 60 q) M).trans hd
  have he : (r : ℤ) ≡ -1 [ZMOD 60] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd, sub_neg_eq_add]
    exact_mod_cast h60
  refine ⟨r,hX,hr,hd,hs,?_,?_,?_⟩
  · intro j m
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_assoc, rK_scale hf hr (inert_at_twist h4 hq' hf), ih]
  · intro j m
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_assoc]
      exact (tau_square_scale hr (dvd_refl _) he _).trans ih
  · intro W N t hw hN ht j m hm
    have hc : Nat.Coprime N r := by
      have hn : N ∣ r+1 := hN.trans ((dvd_mul_left M (60*q)).trans hd)
      exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right r)).symm.of_dvd_left hn
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_assoc]
      exact (hw.2 r hr (he.of_dvd ht) hc _ (by have := hr.ne_zero; positivity)).trans ih

end TauTrack.Corners.InertTwists
