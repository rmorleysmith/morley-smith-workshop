# S55 plan: Hecke on the boundary

Proposed 27 Nov 2026 by the main session, at the owner's request. **Agreed 27 Nov 2026** (the owner, on reading
it: "Yes, go ahead"). Progress: `docs/S55-PROGRESS.md`.

The owner's words (27 Nov 2026, on the bulk/boundary figure): "Yes the picture is good! It begs the question though,
how does this match up with hecke recursion in our level 11 newform? I would you suggest you plan out the
implications here from a high level, I'll review and then we'll see you off to fill in the formalisations - does
that sound ok?"

Ideas log checked. The Hecke operator and the newform 11.2.a.a were given on 10 Nov 2026 ("This was key in the
original investigation"); the curve 11a1 beside `Δ` on 19 Nov (S35). New here: the question of how the
bulk/boundary picture of 27 Nov sits with the Hecke recursion.

Labels: `[Lean]` proved in the corpus, `[script]` checked by an asserting script, `[hand]` reasoning not yet
checked by either, `[memory]` a classical statement not yet checked against a source.

## 1. The answer in one paragraph

The Hecke recursion is one recursion, `x(p^{k+1}) = t_p·x(p^k) − p·x(p^{k−1})`, and it runs on both sides of the
picture with two different numbers `t_p`. On the boundary (the cusps, the Eisenstein series) `t_p = 1 + p`. In the
bulk (the newform `η(z)²η(11z)²`, the curve 11a1) `t_p = a_p`. The two systems are different, but **modulo 5 they are
the same**: `a_p ≡ 1 + p (mod 5)`. And 5 is the size of the boundary: the order of the eta quotient
`(η(z)/η(11z))¹²` at each cusp, the order of the cusp class, the rational torsion of the curve. So the torsion is the
part of the curve on which the bulk recursion and the boundary recursion cannot be told apart.

Most of this is already proved in the corpus, in separate places and under other names. What is missing is the
statements that join them, and the same thing at levels 27 and 32 and on the Hodge side.

## 2. What is already proved (checked 27 Nov 2026)

| statement | where | label |
|---|---|---|
| `a(n) ≡ σ*(n) (mod 5)` for every `n ≥ 1`, `σ*(n) = Σ_{d ∣ n, 11 ∤ d} d`; `a(p) ≡ 1 + p (mod 5)` | `ElevenFive/Congruence.lean` (`newform11_modEq_sigmaStar`, `newform11_prime_modEq`), S35(b) | `[Lean]` |
| the point `(5, 5)` of 11a1 has order 5 over every field with `11 ≠ 0`; `a_q(E) ≡ q + 1 (mod 5)` | `ElevenFive/Torsion.lean` (`frobeniusTrace_modEq`) | `[Lean]` |
| `τ(n) ≡ σ₁₁(n) (mod 691)`, from `E₄³ = E₁₂ + (720 − 65520/691)Δ` | `RamanujanTau/Basic.lean` | `[Lean]` |
| `(η(z)/η(11z))¹²` is invariant under `Γ₀(11)`, with divisor `5(0) − 5(∞)` | S48 stage 7(b) | `[Lean]` |
| the cusp class has order exactly 5; `#E(ℚ)_tors = 5`; `c₁₁ = 5` | S48 stages 5(a), 12(b), 12(d) | `[Lean]` |
| `η(z)²η(11z)²` spans `S₂(Γ₁(11))` and is an eigenform of every `T_n` | S52 `EtaPairEigen.lean` | `[Lean]` |
| the Hecke relation on every path between cusps (modular symbols); `T₂` on Manin symbols | S52 steps 2(a), 2(b) | `[Lean]` |
| the cuspidal group from eta quotients: `ℤ/5`, `ℤ/11`, `ℤ/3`, `ℤ/4` at 11, 23, 27, 32 | `s54_cusp_torsion.py` | `[script]` |
| a zero moving from `ρ` to the cusp; bulk + boundary `= k/12` | `s54_bulk_boundary.py` | `[script]` |

Checked for this plan by a one-off script: `5θ² = 12G + 8f` at level 11; `E₁₂ = (441E₄³ + 250E₆²)/691`;
`#E(𝔽_p) ≡ 0 (mod 4)` at 32 and `(mod 3)` at 27, `(mod 8)` and `(mod 9)` at split primes;
`c_p(η(4z)⁶) ≡ 2p (mod 16)` at `p ≡ 1 (mod 4)`.

## 3. The implications, from a high level

**(a) The Eisenstein series is the logarithmic derivative of the boundary function.** With
`u = (η(z)/η(11z))¹²`, `q·(d/dq) log u = −5 − 12·Σ σ*(n)qⁿ` `[hand]`. That is half of TauCeti's `correctedE2 11`
`= E₂(z) − 11E₂(11z)`. So the constant term (the `5`) is the order of `u` at the cusp, a residue: the contour
integral the owner asked for. The coefficients `σ*(n)` obey the Hecke recursion with `t_p = 1 + p`, and `t₁₁ = 1`.

**(b) Two recursions, one modulo 5.** The polynomial of Frobenius is `X² − a_pX + p` on the curve and
`(X − 1)(X − p)` on the boundary. Modulo 5 they are equal. The root `1` is the torsion point, fixed by Frobenius; the
root `p` is the other half of the 5-torsion. In the Eisenstein-part / cusp-part map of 27 Nov: the 5-torsion of the
curve is where the cusp part looks Eisenstein.

**(c) Modularity of 11a1 modulo 5 needs no input.** The curve gives `a_p(E) ≡ 1 + p` and the form gives
`a_p(f) ≡ 1 + p`, each `[Lean]`. So `a_p(E) ≡ a_p(f) (mod 5)` for every `p ≠ 11`, with no modularity theorem. The
full equality is Eichler's (the named input of S52). The boundary proves the part of it that the torsion can see.

**(d) The same at the CM levels, where it is now a corollary.** From `gauss32`: `p + 1 − a_p = (m + 1)² + 4k²`,
divisible by 4, and by 8 at `p ≡ 1 (mod 4)`. From `gauss27`: `4(p + 1 − a_p) = (a_p − 2)² + 27d²`, divisible by 9. So
`a_p ≡ 1 + p` modulo the order of the cuspidal group (4 at 32, 3 at 27) `[script]`, to be made `[Lean]`.

**(e) The level-1 parallel is Ramanujan's 691.** On the line `E₄³ − λE₆²` the two Hecke eigenforms are `Δ` at
`λ = 1` (everything on the boundary) and `E₁₂` at `λ = −250/441` (`[script]` when planned; `[Lean]` since, `S55/LambdaLine.lean`). They are congruent modulo 691, the
numerator of the constant term of `E₁₂`. At level 11 and weight 2 the numerator is 5. So `τ(n) ≡ σ₁₁(n) (mod 691)`
and `a(n) ≡ σ*(n) (mod 5)` are one statement: *a cusp form and an Eisenstein series are congruent modulo the
boundary term of the Eisenstein series.*

**(f) BSD at 11a1, read on the boundary.** `L(E, 1)/Ω = 1/5` (S51 `[script]`) is the cusp-to-cusp integral. On the
other side of the formula `c₁₁·#Ш/#E(ℚ)²_tors = 5·1/25`. Every 5 is a boundary quantity: `c₁₁` from the
degeneration at 11 (S48 stage 9), the torsion from the cusps. The modular-symbol form `[hand]`:
`(1 + p − a_p)·L(E, 1)/Ω` is an integer combination of closed-path periods, and `1 + p − a_p = #E(𝔽_p)` is divisible
by 5. That is where the denominator comes from.

**(g) Hodge.** On `H²(E_i × E_i)` the algebraic classes have Frobenius eigenvalue `p` (the boundary-like, Eisenstein
value), and the transcendental part has `c_p(η(4z)⁶)`. They agree modulo 16: `c_p(η(4z)⁶) ≡ 2p (mod 16)`
`[script]`. So modulo 16 the transcendental lattice cannot be told from two more algebraic classes. S48 stage 11(b)
proved that `NS ⊕ T` has index `4N²` in the full lattice, 64 at `N = 4`. The conjecture to test `[hand]`: the
congruence modulus and the gluing index are the same phenomenon, the Hodge counterpart of torsion.

**(h) The owner's open question.** How torsion moves when the bulk is changed is not answered by any of this. The
family `E₄³ − λE₆²` is not Hecke-stable except at its two eigenforms, so "moving the zero" and "Hecke recursion" meet
only at the ends. A family that is Hecke-stable all along is a family of levels or of twists, not of `λ`. This needs
its own sheet before it can be staged.

## 4. Proposed formalisations, in order (each ends with a commit; walls end with a construction sheet)

1. **`[Lean]`, small. Modularity modulo the torsion.** `a_p(E11) ≡ a_p(newform11) (mod 5)` for `p ≠ 11`, from the
   two existing theorems. The polynomial form: `X² − a_pX + p ≡ (X − 1)(X − p) (mod 5)`.
2. **`[Lean]`, small. The same at 32 and 27.** `4 ∣ #E_i(𝔽_p)`, `8 ∣` at split primes; `3 ∣ #E_ρ(𝔽_p)`, `9 ∣` at
   split primes; from `gauss32`, `gauss27`. With `modularity_curve32`, the congruence is also a statement about the
   eta quotient: `c_p(η(4z)²η(8z)²) ≡ 1 + p (mod 4)`.
3. **`[Lean]`. The Eisenstein series as `dlog` of the eta quotient.** `logDeriv u = (πi)·correctedE2 11` up to the
   normalisation, from Mathlib's logarithmic derivative of eta (`Discriminant.lean`). Corollary: the constant term
   `−10` is `−2·5`, twice the order of `u` at the cusp. This joins S48 7(b) to S35(b).
4. **`[Lean]`. One recursion.** `σ*` satisfies the Hecke recursion with `t_p = 1 + p`, `t₁₁ = 1` (arithmetic).
   The coefficients of `newform11` satisfy it with `t_p = a_p`: to be read off `EtaPairEigen` if the `q`-expansion
   of `T_p` is in TauCeti; a construction sheet if it is not.
5. **`[Lean]`, small. The Hodge congruence.** `c_p(η(4z)⁶) ≡ 2p (mod 16)` from `coeff_eta16Series_prime`; then the
   comparison with S48 11(b) at `N = 4`, by script first.
6. **`[script]`, then `[Lean]` if the pieces are there. The denominator of `L(E, 1)/Ω` at 11.** The modular-symbol
   identity `(1 + 2 − T₂){0, ∞} =` closed paths at level 11, with S52's `ManinHecke`/`ManinT2`.
7. **`[Lean]` statement, no new proof. The 691 beside the 5.** One theorem file that states both congruences in the
   same form, with the constant terms `691/65520` and `5/12`, and the position `λ = −250/441` of `E₁₂`.
8. **Walls, sheets only.** (i) Hecke correspondences acting on cusps as multiplication by `1 + p` (the corpus has no
   divisor class group of a modular curve; the modular-symbol form of step 6 is the substitute). (ii) The valence
   formula (not a wall: it is in TauCeti, `LevelOne/ValenceFormula.lean`; corrected 27 Nov 2026). (iii) The owner's question (h).

Steps 1, 2, 5 and 7 are a day or less. Steps 3 and 4 depend on what TauCeti has for `E₂` and for `T_p` on
`q`-expansions. Step 6 is the one most likely to stop at a wall.

## 5. What it would and would not give

It would give one account of the "three fives at 11" (and of 691) as the boundary term of an Eisenstein series, with
torsion as the place where bulk and boundary recursions agree; the same at 27 and 32; and a first Hodge-side
congruence of the same kind. It would not give modularity of 11a1 (only its reduction modulo 5), nothing about
rank, and nothing yet about how torsion varies in a family. Every result named is classical (Mazur's Eisenstein
ideal at prime level, whose index TauCeti has as `cuspidalIndex` with the theorem named and not proved, Ramanujan's
congruence); what would be ours is the single frame and its
formalisation.

## 6. Questions for the owner

1. Is "torsion = where the two recursions agree" the match you were after, or did you mean the recursion in the
   prime-power direction (`p, p², p³, …` as steps along the boundary)?
2. Should S55 run before the rest of S54 (K2, the tori at `−23`, the level-27 wall), or after?
3. For (h): which change of the bulk do you have in mind: moving a zero, changing the level, or twisting?
