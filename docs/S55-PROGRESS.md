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

## Step 4: one recursion, two systems of eigenvalues (28 Nov 2026)

`[Lean]` `S55/BoundaryRecursion.lean`, standard axioms.

- `sigmaStar_prime_pow`: **the boundary recursion** `σ*(p^{r+2}) = (1 + p)·σ*(p^{r+1}) − p·σ*(p^r)` for `p ≠ 11`.
- `sigmaStar_eleven_pow`: `σ*(11^r) = 1`. With the corpus's `newform11_eleven_pow'` (`a(11^r) = 1`):
  `newform11_eleven_pow_eq_sigmaStar`, **at the level itself the bulk and the boundary agree exactly**.
- `one_recursion`: for `p ≠ 11` the newform satisfies the recursion with `t_p = a_p` (the corpus's
  `newform11_prime_pow`), the Eisenstein coefficients with `t_p = 1 + p`, and `a_p ≡ 1 + p (mod 5)`.
- `five_dvd_manin_factor`: `5 ∣ 1 + p − a_p`.

The bulk half was already in the corpus (`LevelEleven/Basic.lean`). The plan listed it as to do: corrected here.

## Step 3: the Eisenstein series is the logarithmic derivative of the eta quotient (28 Nov 2026)

`[Lean]` `S55/EisensteinDlog.lean`, standard axioms.

- `u11 z = (η(z)/η(11z))¹²`, the function with divisor `5(0) − 5(∞)` (S48 7(b)).
- **`logDeriv_u11`: `u′(z)/u(z) = πi·(E₂(z) − 11·E₂(11z))`**, the right side being TauCeti's `correctedE2 11`. From
  Mathlib's `logDeriv_eta_eq_E2`.
- `coeff_zero_correctedE2_eq`: the constant term is `−10 = −2·5`.

In the variable `q`: `q·(d/dq) log u = −5 − 12·Σ σ*(n)qⁿ`. The `5` is the order of `u` at the cusp, the residue of
`dlog u` there: the contour integral around the cusp. So three statements that were separate are now joined in
Lean: the divisor `5(0) − 5(∞)` of the eta quotient (S48), the Eisenstein series whose coefficients obey the
boundary recursion (this file), and the congruence `a(n) ≡ σ*(n) (mod 5)` (S35(b)).

## Steps 6 and 7: already in the corpus (found 28 Nov 2026 while formalising)

- **Step 6** is `Manin/Level11.lean` `[Lean]`: the Hecke relation as an identity of functions, Manin's relation
  `(1 + p − a(p))·∫₀^{i∞} f = Σ_{b<p} ∫₀^{b/p} f`, `manin_mem_periodLattice11` (the left side is a period for every
  prime `p ≠ 11`), and `five_mul_L_eq`: `5·L(f, 1) = −2πi·(period of γ₀)`, at `p = 2`, where `1 + 2 − a(2) = 5`.
  With `five_dvd_manin_factor` the reading is complete in Lean: the Hecke representatives move the cusp `0` to the
  cusps `b/p` (the boundary is carried to the boundary), the factor `1 + p − a_p` is the difference between the
  boundary eigenvalue and the bulk eigenvalue, and it is divisible by 5 at every prime.
- **Step 7**: `RamanujanTau/Basic.lean` has `τ(n) ≡ σ₁₁(n) (mod 691)` with the Hecke recursion of `τ`
  (`ramanujanTau_prime_pow`) and `E₄³ = E₁₂ + (720 − 65520/691)Δ`; `ElevenFive/Congruence.lean` has the level-11
  form and says in its header that it is the analogue. The position of `E₁₂` on the line `E₄³ − λE₆²`
  (`λ = −250/441`) is `[script]`; it needs `Δ = (E₄³ − E₆²)/1728`, not located in the libraries.

## Step 5, second half: the congruence against the gluing index (not matched)

`c_p(η(4z)⁶) ≡ 2p (mod 16)` is sharp: `c_p = 2p − 16k²` with `k` odd for `p ≡ 5 (mod 8)`. S48 stage 11(b) has
`Λ²ℤ⁴/(NS ⊕ T) ≅ (ℤ/2N)²`, that is `(ℤ/8)²` of order 64 at `N = 4`. The moduli 16 and 8 are not the same number,
and no statement linking them has been found. The conjecture of the plan, §3(g), stays open `[hand]`.

## Step 8: the walls (sheets)

- **Hecke on the cusps as divisors.** The corpus has no divisor class group of a modular curve, so "`T_p` multiplies
  the cusp class by `1 + p`" cannot be stated as such. Its substitute is Manin's relation above, which is in Lean.
  What would be needed for the statement itself: the Jacobian or `Pic⁰` of `X₀(11)`, and Hecke correspondences.
- **The valence formula.** Not in Mathlib or TauCeti. Objects: a modular form of level 1, its orders at the points
  of the fundamental domain and at the cusp. Route: the contour integral of `f′/f` checked numerically in
  `s54_bulk_boundary.py`. Missing: the contour (arcs through `i` and `ρ` with indentations) and the limit of the
  top edge. Not attempted.
- **How torsion moves when the bulk is changed** (the owner, 28 Nov). No sheet yet: the family `E₄³ − λE₆²` is
  Hecke-stable only at its two eigenforms. To be put to the owner: which change (level, twist, or a zero) is meant.

## Where S55 stands

Steps 1–5 are in Lean (5: the congruence; its comparison with S48 is open). Steps 6 and 7 were already in the corpus.
Step 8 is three sheets. Nothing in S55 is conditional on a named input.
