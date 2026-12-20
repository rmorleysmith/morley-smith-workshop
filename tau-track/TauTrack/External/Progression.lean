/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.External.Ordinary

/-!
# Simultaneous inertness and ordinary reduction

The modulus is 8 · 17 · 73 · 89 · 113. The residue 431 is 7 modulo 8 and
a nonsquare modulo each of the four levels. Since each level is 1 modulo 4,
quadratic reciprocity gives the inertness conditions in the desired direction.
-/

@[expose] public section

open WeierstrassCurve
open TauTrack.BSDLadder.Level17 TauTrack.Level73 TauTrack.Level89 TauTrack.Level113

namespace TauTrack.External

variable {q : ℕ} [Fact q.Prime]

private theorem nonsquare431 {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 3) (hr : q ≡ 431 [MOD p])
    (hn : ∀ x : ZMod p, (431 : ZMod p) ≠ x * x) : ¬ IsSquare (p : ZMod q) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← legendreSym.eq_neg_one_iff', legendreSym.quadratic_reciprocity_one_mod_four hp4
    (by omega), legendreSym.eq_neg_one_iff', (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr]
  rintro ⟨x,hx⟩
  exact hn x (by simpa using hx)

/-- Every prime in the progression works for all four base curves. -/
theorem ordinary_of_progression (hr : q ≡ 431 [MOD 99845896]) :
    q % 8 = 7 ∧ ¬ IsSquare (17 : ZMod q) ∧ ¬ IsSquare (73 : ZMod q) ∧
      ¬ IsSquare (89 : ZMod q) ∧ ¬ IsSquare (113 : ZMod q) ∧
      OrdinaryAt E17Q q ∧ OrdinaryAt E73Q q ∧ OrdinaryAt E89Q q ∧ OrdinaryAt E113Q q := by
  have h8 : q % 8 = 7 := Nat.ModEq.of_dvd (by decide : 8 ∣ 99845896) hr
  have h4 : q % 4 = 3 := by omega
  have h17 := nonsquare431 (p := 17) (by decide) (by decide) h4
    (Nat.ModEq.of_dvd (by decide) hr) (by decide +kernel)
  have h73 := nonsquare431 (p := 73) (by decide) (by decide) h4
    (Nat.ModEq.of_dvd (by decide) hr) (by decide +kernel)
  have h89 := nonsquare431 (p := 89) (by decide) (by decide) h4
    (Nat.ModEq.of_dvd (by decide) hr) (by decide +kernel)
  have h113 := nonsquare431 (p := 113) (by decide) (by decide) h4
    (Nat.ModEq.of_dvd (by decide) hr) (by decide +kernel)
  exact ⟨h8, by simpa using h17, by simpa using h73, by simpa using h89, by simpa using h113,
    ordinary17 h8 (by simpa using h17), ordinary73 (by omega) h4 (by simpa using h73),
    ordinary89 (by omega) h4 (by simpa using h89), ordinary113 (by omega) h4 (by simpa using h113)⟩

/-- Arbitrarily large simultaneous twisting primes. -/
theorem progression (X : ℕ) :
    ∃ q > X, ∃ _ : Fact q.Prime, q ≡ 431 [MOD 99845896] ∧ q % 8 = 7 ∧
      ¬ IsSquare (17 : ZMod q) ∧ ¬ IsSquare (73 : ZMod q) ∧
      ¬ IsSquare (89 : ZMod q) ∧ ¬ IsSquare (113 : ZMod q) ∧
      OrdinaryAt E17Q q ∧ OrdinaryAt E73Q q ∧ OrdinaryAt E89Q q ∧ OrdinaryAt E113Q q := by
  obtain ⟨q,hq,hp,hr⟩ := Nat.forall_exists_prime_gt_and_modEq X
    (by decide : 99845896 ≠ 0) (by decide : Nat.Coprime 431 99845896)
  let : Fact q.Prime := ⟨hp⟩
  exact ⟨q,hq,‹Fact q.Prime›,hr,ordinary_of_progression hr⟩

end TauTrack.External
