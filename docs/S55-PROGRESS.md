# S55 progress: Hecke on the boundary

Plan: `docs/S55-PLAN.md`.

## The owner's words

- **28 Nov 2026, to the main session** (the question): "Yes the picture is good! It begs the question though, how
  does this match up with hecke recursion in our level 11 newform? I would you suggest you plan out the implications
  here from a high level, I'll review and then we'll see you off to fill in the formalisations - does that sound ok?"
- **28 Nov 2026, to the main session** (on the plan): "Yes, go ahead"

## Steps 1, 2 and 5: `a_p ≡ 1 + p` modulo the torsion (28 Nov 2026)

`[Lean]` `tau-track/TauTrack/S55/TorsionCongruence.lean`. Standard axioms; no `sorry`, `axiom` or `native_decide`.

- `modularity_mod_five`: **`a_p(11a1) ≡ a_p(η(z)²η(11z)²) (mod 5)` for every prime `p ≠ 11`, with no modularity
  input.** The curve side is the point of order 5 (`ElevenFive/Torsion.lean`), the form side is the Eisenstein
  congruence (`ElevenFive/Congruence.lean`); each gives `1 + p`.
- `frobenius_poly_mod_five`: `X² − a_pX + p ≡ (X − 1)(X − p) (mod 5)`. The bulk polynomial is the boundary
  polynomial modulo 5.
- Level 32: `four_dvd_card_curve32` (`4 ∣ p + 1 − a_p` at every odd prime), `eight_dvd_card_curve32` (`8 ∣` at
  `p ≡ 1 (mod 4)`), and `coeff_eta32Series_modEq`: **`c_p(η(4z)²η(8z)²) ≡ 1 + p (mod 4)`**.
- Level 27: `three_dvd_card_curve27` (`3 ∣ p + 1 − a_p` at every prime `p ≠ 3`), `nine_dvd_card_curve27` (`9 ∣` at
  `p ≡ 1 (mod 3)`).
- Hodge: `coeff_eta16Series_modEq`: **`c_p(η(4z)⁶) ≡ 2p (mod 16)`** at `p ≡ 1 (mod 4)`.

The moduli 5, 4, 3 are the orders of the cuspidal groups cut out by eta quotients at levels 11, 32, 27
(`s54_cusp_torsion.py`).
