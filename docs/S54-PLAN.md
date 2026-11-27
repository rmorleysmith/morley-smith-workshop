# S54 plan: one ladder, from eta to the curves at the CM levels

Proposed 27 Nov 2026 by the main session, at the owner's request (relayed from a side session: "Instruct them to
plan the next step and present it to me"). S53 (`docs/S53-PLAN.md`) is also proposed and not started.

**Agreed 27 Nov 2026: S54 runs before S53.** The owner's words: "Whichever will get us further towards pushing into
unknown territory, I like the sound of pursuing Dedekinds as it underlies a lot of our constructions." The stage 4
wall is to be attempted (`attempt the walls`, 26 Nov 2026). The work runs step by step in the main session, and
each commit is pushed.

Then, the same day: "Sorry - I meant Dedekind's work, and I'm not suggesting it isn't classical, but I'm hoping we can
reveal more about the results and find links between them and our tori". So the plan now runs on Dedekind's work as a
whole: eta, zeta, ideals and their classes, and the sums named after him. Each piece is read on the flat tori
`ℂ/Λ` of the corpus. Strands T, K and R below were added for this. The CM stages 1–6 stay as strand C.

## Dedekind's work on the tori (added 27 Nov 2026)

| Dedekind | on a torus `ℂ/Λ`, `Λ = ℤ + ℤτ` | in hand |
|---|---|---|
| ideals and ideal classes of `𝒪_K` (`K` imaginary quadratic) | the tori with CM by `𝒪_K`, one for each class: `ℂ/𝔞` | Mathlib `ClassGroup`; ours, S42 `ClassZeta.lean` |
| `ζ_K` | the sum over those tori of their Epstein zetas `Z_𝔞(s) = Σ' N(λ)^{−s}` | `[Lean]` S42 `dedekindZeta_eq_sum_partialZeta`, `partialZeta_eq_LSeries` |
| `η(τ)` | the Kronecker limit: the constant term at `s = 1` of the torus's Epstein zeta `E*(τ, s)` is `−log(√y·|η(τ)|²)` up to constants | `E*` continued, residue `π`, `E*(τ, 0) = −1` `[Lean]` (`Zeros/EisensteinFE.lean`); the limit formula `[Lean]` at `s = 1` (S54 K1, `S54/KroneckerLimit.lean`, 27 Nov 2026) |
| the multiplier of `η`, through Dedekind sums `s(d, c)` | the monodromy `γ ∈ SL₂(ℤ)` of a torus bundle over the circle (the mapping torus of `γ` on `ℂ/Λ`); Rademacher's `Φ(γ)` | TauCeti `DedekindSum.lean` (with reciprocity), `DedekindEta/DedekindSum.lean`; the mapping-torus reading `[memory]` (Atiyah, *The logarithm of the Dedekind η-function*, 1987) |
| `ψ(N) = N∏(1 + 1/p)` | the number of sheets of `X₀(N) → X(1)`, i.e. the degree-`N` cyclic isogenies of a torus | Mathlib/TauCeti index of `Γ₀(N)` (used for the Sturm bounds) |

**Strand T (tori as ideal classes).** At discriminant `−23` there are three tori, for the classes of `[1, 1, 6]`,
`[2, 1, 3]` and `[2, −1, 3]`. Lead A says the weight-1 eta pair is half the difference of their theta series. With
S42's `classL`, the `L`-function of the cubic class character is the same half-difference of their Epstein zetas.
- T1 `[Lean]`: stage 5 below (lead A), stated on the three tori.
- T2 `[Lean]`: `L(s, χ) = L(η(z)η(23z), s)` for the cubic character `χ` of `Cl(−23)`, from T1 and `classL`. That makes
  the weight-1 eta pair, the class group of `ℚ(√−23)` and its three tori one object.

**Strand K (Kronecker's limit formula).** A wall to attempt.
- K1 `[Lean]`: `∂_s E*(τ, s)|_{s=0} = −2 log(√y·|η(τ)|²) + c₀`, with `c₀` explicit. Route `[hand]`: the
  difference is harmonic (`y²Δ E* = s(s − 1)E*`, differentiated at `s = 0`, gives `y²Δ ∂_sE* = 1`; and
  `y²Δ(−2 log √y) = 1`, `log|η|²` harmonic). It is `SL₂(ℤ)`-invariant (`|η|²√y` is invariant) and of moderate growth,
  so it is constant. The functional equation moves it to `s = 1`.
  **Done 27 Nov 2026** at `s = 1`, by a different route: the lattice row by row, each row against its integral, and
  Tannery's theorem (`tendsto_realEisenstein_sub_pole`; CS-K in `docs/S54-PROGRESS.md`). The `s = 0` form follows
  from the functional equation and is not yet stated in Lean.
- K2 `[Lean]`: summed over the class tori, the constant term of `ζ_K` at `s = 1` (or `ζ_K′(0)`) is a sum of
  `log(√y_𝔞·|η(τ_𝔞)|²)`. For a class character `χ ≠ 1`: `L(1, χ) = −(2π/(w√|d|))·Σ_𝔞 χ(𝔞) log(√y_𝔞·|η(τ_𝔞)|²)`.
  At `−23`, with T2, this gives `L(η(z)η(23z), 1)` from `|η|` at the three tori.
- K3 `[script]`: the Chowla–Selberg value of `|η|` at the CM tori (`τ = i`, `ρ`) against `Γ(1/4)`, `Γ(1/3)`.

**Strand R (Dedekind sums and mapping tori).**
- R1 `[Lean]`: Rademacher's `Φ(γ) = (a + d)/c − 12·sgn(c)·s(d, |c|)` (and `b/d` at `c = 0`) is an integer, from
  TauCeti's multiplier (`ε(γ)` is a 24th root of unity).
- R2 `[Lean]`: `Φ(AB) = Φ(A) + Φ(B) − 3·sgn(c_A c_B c_{AB})`, so `Φ` is a quasi-morphism, and the defect comes from
  the square root in `√(cτ + d)`. The class function is not `Φ` but `Ψ(γ) = Φ(γ) − 3·sgn(c(a + d))` (corrected
  27 Nov 2026 by `s54_rademacher_phi.py`: `Φ` moves under conjugation). In Lean so far: the law mod 12, through
  the character `ε²`.
- R3 `[script]`: on hyperbolic `γ`, whose mapping tori are the torus bundles with a unit `ε` of a real quadratic
  field as monodromy, `Φ` against the values of that field's partial zeta at `s = 0` (Meyer; Hirzebruch) `[memory]`.
  This turns Dedekind sums into Dedekind zeta values for real quadratic fields, the case that has no CM tori.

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

**Stage 7. Package.** `docs/S54-PACKAGE.md`, DICTIONARY §14 ("the ladder"; "Dedekind on the tori"), HODGE-STATUS, ROADMAP row S54.

## 3. Order and size

Stage 0(a) done (`scripts/numerics/s54_cm_ladder.py`, see `docs/S54-PROGRESS.md`). Order: R1–R2 (short; TauCeti
has the sums) → C1–C3 and stage 6 → T1–T2 → K1–K2 (the Kronecker wall) → C4 (the Hecke theta wall). Strand R and
the stages of strand C are each a day or less on the S52 pattern. T1 repeats S52 step 3(c) at weight 1. K1 and C4
are the walls.

## 4. What it would and would not give

It would give the full triangle at 27 and 32, if stage 4 closes. Without stage 4 it gives the curve–Hecke edge
everywhere and the eta edge at half the primes. Either way, in Lean it gives eta, an eta quotient and a Dedekind
zeta function as one object. It gives nothing for 11a1 or 37a1: they have no CM, so their `L`-functions are not
Hecke `L`-functions. There the eta-quotient edge needs Eichler–Shimura, which this plan does not touch. The
results are classical: `L(E, s) = L(ψ, s)` for CM curves is Deuring's (1950s), and with Hecke's theta series it
gives modularity `[memory]`. What would be ours is the route through the ladder and its formalisation.

## 5. Decided

S54 before S53; walls attempted; step by step in the main session (27 Nov 2026).
