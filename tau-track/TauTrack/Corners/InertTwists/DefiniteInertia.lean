/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.LargeImage.TateTransvection
import TauTrack.LocalTamagawa.PrimePower
import TauTrack.BSDLadder.Curve17a1
import TauTrack.Level73.Modularity73
import TauTrack.Level89.Modularity89
import TauTrack.Level113.Modularity113

/-!
# Residual ramification at the four original conductors

This is the local condition in Kim, Assumption 4.21(3), whenever its
congruence applies. It also removes the original level from the loss
term in Sweeting's Lemma 4.6.5 (94-page author version).
-/

open TauCeti WeierstrassCurve ValuativeRel TauTrack.LargeImage TauTrack.LocalTamagawa
open TauTrack.BSDLadder.Level17 TauTrack.Level73 TauTrack.Level89 TauTrack.Level113
open TauTrack.HodgeRho.LocalFrobenius TauTrack.FontaineLaffaille

open scoped Classical
namespace TauTrack.Corners.InertTwists

def InertiaMoves (N : ℕ) [Fact N.Prime] (W : WeierstrassCurve ℤ) (p : ℕ) : Prop :=
  ∃ σ : Gal(AlgebraicClosure ℚ_[N]/ℚ_[N]), σ ∈ inertiaSubgroup ℚ_[N] ∧
    ∃ Q : ((W⁄ℚ_[N])⁄(PadicAlgCl N)).toAffine.Point, p • Q = 0 ∧
      Affine.Point.map σ.toAlgHom Q ≠ Q

private theorem inertia_moves_of_disc {N p : ℕ} [hN : Fact N.Prime] [hp : Fact p.Prime]
    (W : WeierstrassCurve ℤ) (hp2 : p ≠ 2) (hc : ¬ (N : ℤ) ∣ W.c₄)
    {e : ℕ} (he : e = 2 ∨ e = 4) (h : W.Δ.natAbs = N^e) : InertiaMoves N W p := by
  have hd : W.Δ ≠ 0 := Int.natAbs_ne_zero.mp (h.symm ▸ pow_ne_zero e hN.out.ne_zero)
  have hdv : (N : ℤ) ∣ W.Δ := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, h]
    exact dvd_pow_self _ (by omega)
  have hn : ¬ p ∣ padicValInt N W.Δ := by
    rw [padicValInt_of_natAbs_eq_prime_pow h]
    have hh : ¬ p ∣ 2 := fun h2 =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h2)
    rcases he with rfl | rfl
    · exact hh
    · exact fun h4 => hh (hp.out.dvd_of_dvd_pow (n := 2) h4)
  obtain ⟨σ,hσ,_,hm⟩ := exists_inertia_transvection W hd hdv hc hn
  exact ⟨σ,hσ,hm⟩

theorem definite_inertia {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    InertiaMoves 17 curve17a1 p ∧ InertiaMoves 73 curve73a1 p ∧
    InertiaMoves 89 curve89 p ∧ InertiaMoves 113 curve113 p := by
  exact ⟨inertia_moves_of_disc _ hp2 (by decide) (.inr rfl) (by decide),
    inertia_moves_of_disc _ hp2 (by decide) (.inl rfl) (by decide),
    inertia_moves_of_disc _ hp2 (by decide) (.inl rfl) (by decide),
    inertia_moves_of_disc _ hp2 (by decide) (.inl rfl) (by decide)⟩

end TauTrack.Corners.InertTwists
