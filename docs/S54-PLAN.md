# S54 plan: one ladder, from eta to the curves at the CM levels

Proposed 27 Nov 2026 by the main session, at the owner's request (relayed from a side session: "Instruct them to
plan the next step and present it to me"). **Not started; staging not agreed.** S53 (`docs/S53-PLAN.md`) is also
proposed and not started. The owner decides which comes first.

The key fact this plan is built on: `docs/S52-PROGRESS.md`, "Key fact: one ladder". The owner's words: the same
file, "The owner's words", third side session.

## 0. The idea in one paragraph

Eta is the degree-1 seed: `η = Σ χ₁₂(n) q^{n²/24}` (proved, `S52/EtaTwelve.lean`). An eta quotient that is a Hecke
eigenform is a curve, at degree 2. A Dedekind zeta function multiplies one row back together. At two levels the
three are one object. At level 27 there are three: the curve `y² + y = x³` (27a3, whose rank and points S52
proved by our own descent), the eta quotient `η(3z)²η(9z)²`, and a Hecke character `ψ` of `ℚ(ρ)`, the field whose
Dedekind zeta is `ζ·L(χ₋₃)`. At level 32 the three are `y² = x³ − x`, `η(4z)²η(8z)²` and a Hecke character of
`ℚ(i)`. If the three edges of the triangle are closed, the `L`-function of the curve is an eta quotient's with no
modularity input. That is modularity for these two curves, proved from the ladder, in our framework. The same
plan puts the weight-1 rung (the eta pair at 23) and the Hodge rung (`E_i × E_i`) on the ladder.

## 1. What is in hand (checked 27 Nov 2026)

| piece | where |
|---|---|
| `etaQuotientCuspForm N r k`: any eta quotient satisfying Ligozat's conditions is a cusp form on `Γ₁(N)`, with its character on `Γ₀(N)` | TauCeti `ModularForms/DedekindEta/Nebentypus.lean` |
| a space of cusp forms is a line when an eta quotient in it has order exactly 1 at every cusp (divide, weight 0 is constant) | ours, `S52/EtaPairEigen.lean` (`cuspForm_eq_smul_etaPairCuspForm`, six prime levels) |
| `J(χ, χ)` for `χ` cubic is primary and equals the primary generator `π` of the prime | TauCeti `Cyclotomic/Three/JacobiSum.lean` |
| `−χ(−1)J(χ, χ)` for `χ` quartic is primary and equals `π` | TauCeti `Cyclotomic/Four/JacobiSum.lean` |
| Gauss and Jacobi sums, `J(χ, φ)J(χ⁻¹, φ⁻¹) = q` | Mathlib `NumberTheory/JacobiSum/Basic.lean` |
| theta series of a lattice, inversion by Poisson summation, cusp conditions at prime level | TauCeti `ModularForms/ThetaSeries/`; ours, `S52/Cusp37.lean` (level 37) |
| Hecke's theta series with a harmonic polynomial, on the imaginary axis only | TauCeti `LFunctions/Grossencharacter/Theta.lean`, `Theta/Harmonic.lean` |
| `ζ` of `ℚ(ζ₁₂)` as four characters | ours, `Dedekind/Twelve.lean` |
| traces of the `S₃` representation at 23 against `η(z)η(23z)` | ours, `scripts/numerics/artin_s3_level23.py` |

Leads A and C and the motif sheet: `docs/S52-PROGRESS.md`, Leads, "Three motifs from the anchors".

## 2. Stages

Labels: `[Lean]`, `[script]`, `[hand]`. "Attempt" marks a stage that may stop at a wall. If it does, it ends
with a construction sheet.

**Stage 0. Sources and one check.**
- (a) `[script]` The factorisation `L(H²(E_i × E_i), s) = ζ(s − 1)²·ζ_{ℚ(i)}(s − 1)·L(ψ², s)`, local factor by local
  factor at `p < 10⁴`, and the same for 27a3 over `ℚ(ρ)`. It turns the `[hand]` line of the key fact into a checked
  one (or corrects it).
- (b) Source search: identities for `η(3z)²η(9z)²` and `η(4z)²η(8z)²` as Hecke theta series (Schoeneberg; Köhler,
  *Eta products and theta series identities*; Martin–Ono), and the weight-1 identity at 23. Record which route each
  uses.

**Stage 1. The degree-1 rung, stated once.** `[Lean]`, small. The Dirichlet series of eta's coefficients
(`n ↦ χ₁₂(n)` on `n ≡ ±1 (mod 6)`) is `L(s, χ₁₂)`, and `L(s, χ₁₂)` is a factor of `ζ_{ℚ(ζ₁₂)}`. This joins
`EtaTwelve.lean` to `Dedekind/Twelve.lean` in one statement.

**Stage 2. Level 27 and level 32, the eta side.** `[Lean]`.
- (a) `η(3z)²η(9z)²` and `η(4z)²η(8z)²` as cusp forms of weight 2 with trivial character on `Γ₀(27)` and `Γ₀(32)`,
  from `etaQuotientCuspForm`. The Ligozat orders are 1 at every cusp of `Γ₀(27)`, by hand (six cusps, total
  `2·36/12 = 6`).
- (b) `S₂(Γ₀(27))` and `S₂(Γ₀(32))` are lines, by the division argument of `EtaPairEigen.lean`, moved from `Γ₁(p)`
  to `Γ₀(N)`. The cusp widths of `Γ₀(N)` are what make the orders exactly 1.
- (c) The coefficients vanish off `n ≡ 1 (mod 3)` (resp. `n ≡ 1 (mod 4)`), because every exponent of the
  product is. So `c(p) = 0` at every `p ≡ 2 (mod 3)` (resp. `p ≡ 3 (mod 4)`).

**Stage 3. Level 27 and level 32, the curve side.** `[Lean]`.
- (a) `#E(𝔽_p) = p + 1` on `y² + y = x³` for `p ≡ 2 (mod 3)` (cubing is a bijection), and on `y² = x³ − x` for
  `p ≡ 3 (mod 4)` (`x ↦ −x`). With 2(c): `a_p(E) = c(p)` at half the primes, with no input.
- (b) `a_p(E) = π + π̄` at `p ≡ 1 (mod 3)`, with `π` the primary prime of `ℤ[ρ]` above `p`. The count is a sum of
  characters, the sum is a Jacobi sum, and TauCeti's `J(χ, χ) = π` closes it. The same at `p ≡ 1 (mod 4)` with
  `ℤ[i]` and the quartic Jacobi sum. Then `L(E, s) = L(ψ, s)` as Euler products, coefficient by coefficient. This is
  the curve–Hecke-character edge (Deuring and Weil's route), and it uses no modular forms.

**Stage 4. The closing edge: the eta quotient is the Hecke theta series.** Attempt.
`c(p) = π + π̄` for the eta quotient. Two routes, one to be chosen after stage 0(b):
- (i) Build the theta series `Σ_{α ≡ 1 (mod 3)} α·q^{N(α)}` on `ℤ[ρ]` as a cusp form on `Γ₀(27)`: Poisson summation
  with the harmonic polynomial `α ↦ α`, on all of `ℍ`. TauCeti has the polynomial version on the imaginary axis
  only. Then 2(b) and one coefficient give the identity (Sturm bound at 27: 6).
- (ii) A product identity: `η(3z)²η(9z)² = b(q³)c(q³)/3` with the Borweins' cubic theta functions
  `b = η(z)³/η(3z)` and `c = 3η(3z)³/η(z)` (`[hand]`: the eta exponents cancel), then the theta side of `b` and `c`.
If it closes: 2, 3 and 4 together give **`L(27a3, s) = L(η(3z)²η(9z)², s) = L(ψ, s)`**. That is the modularity of
27a3, with no named input. Then S52's three-input BSD shape at 27a3 loses its modularity input. The same holds at 32.

**Stage 5. The weight-1 rung at 23 (lead A).** `[Lean]`.
- (a) `θ_{[1,1,6]}` and `θ_{[2,1,3]}` (discriminant `−23`) as modular forms of weight 1 on `Γ₁(23)`, and their
  half-difference as a cusp form. This reuses `Cusp37.lean` (inversion, coset representatives at a prime level)
  with weight 1 and the character `χ₋₂₃`.
- (b) `η(z)η(23z) = (θ_{[1,1,6]} − θ_{[2,1,3]})/2` from the line `S₁(Γ₁(23))` (`finrank_cuspForm_etaPair`) and one
  coefficient. Corollary: `r_{[1,1,6]}(n) − r_{[2,1,3]}(n) = 2c(n)` for every `n`.
- (c) `[script]`, and `[Lean]` to a bound by `decide`: `c(p)` is the trace of Frobenius in the `S₃`-field of
  `x³ − x − 1`, i.e. (number of roots mod `p`) − 1. For every `p` this is class field theory (the Hilbert class
  field of `ℚ(√−23)`). It is to be stated as a named input, and checked to be true as stated, with a witness lemma.

**Stage 6. The Hodge rung.** `[Lean]`, small once 3(b) is done at level 32. The local identity
`2p + a_p² = 3p + χ₋₄(p)·p + t_p(ψ²)` at every good `p`, with `t_p(ψ²) = π² + π̄²` (split) or `0` (inert). It is the
Frobenius form of "the fourth Hodge class of `E_i × E_i` enters through `ζ_{ℚ(i)}`". With S43's four curves
(`E × 0`, `0 × E`, `Δ`, `Γ_i`), it says which of the four is seen over `ℚ` and which over `ℚ(i)`.

**Stage 7. Package.** `docs/S54-PACKAGE.md`, DICTIONARY §14 ("the ladder"), HODGE-STATUS, ROADMAP row S54.

## 3. Order and size

Recommended order: 0 → 1 → 2 → 3 → 6 → 5 → 4. Stages 1, 2, 3(a) and 6 are each a day or less on the S52
pattern. Stage 3(b) is the largest of the sure stages (character sums to Jacobi sums). Stage 5 repeats S52 step 3(c)
at weight 1. Stage 4 is the wall: it is attempted last, when everything it needs is in place.

## 4. What it would and would not give

It would give the full triangle at 27 and 32, if stage 4 closes. Without stage 4 it gives the curve–Hecke edge
everywhere and the eta edge at half the primes. Either way, in Lean it gives eta, an eta quotient and a Dedekind
zeta function as one object. It gives nothing for 11a1 or 37a1: they have no CM, so their `L`-functions are not
Hecke `L`-functions. There the eta-quotient edge needs Eichler–Shimura, which this plan does not touch. The
results are classical: `L(E, s) = L(ψ, s)` for CM curves is Deuring's (1950s), and with Hecke's theta series it
gives modularity `[memory]`. What would be ours is the route through the ladder and its formalisation.

## 5. For the owner to decide

1. Whether S54 runs before S53.
2. Whether stage 4 is attempted in this batch or left as a construction sheet.
3. Whether to run it as a Ralph loop (a brief `docs/RALPH-S54.md` would be written first) or step by step here.
