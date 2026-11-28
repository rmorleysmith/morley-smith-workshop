# S56: the lattice-point path (plan, 27 November 2026)

Status: **agreed by the owner as a roadmap and target** (27 Nov 2026, in a side session; his words are in
`docs/S56-PROGRESS.md`). Loop prompt: `docs/RALPH-S56.md`.

## Where it starts

S54 closed both CM triangles in Lean with no modularity input (`docs/S54-PROGRESS.md`, CS-C4-27 "Closed", and "The
Hodge rung at `ρ`"):

| torus | weight 1 | weight 2 (the curve) | weight 3 (`H²(E × E)`, transcendental part) |
|---|---|---|---|
| `ℂ/ℤ[i]` | `θ(4z)²`, signed, over `ℤ[i]` | `η(4z)²η(8z)²` (`modularity_curve32`) | `η(4z)⁶` (`trace_H2_eq_eta`) |
| `ℂ/ℤ[ω]` | `Θ_hex(3z)`, over `ℤ[ω]` | `η(3z)²η(9z)²` (`modularity_curve27`) | `η(3z)²η(9z)²·Θ_hex(3z)` (`trace_H2_curve27`) |

**The method.** An identity between forms is a bijection between lattice points (or an involution that reverses a
sign), and the weight carried by the point decides which object appears: `1` gives the theta series of the lattice,
`α` the curve, `α²` the surface. Lean: `S54/LatticeSeries.lean` (`ser`, `ser_mul`, `expand_ser`),
`S54/Level27Series.lean` (`finsum_mem_bij`, `finsum_mem_involution`, `finsum_mem_split2/3`).

The owner's question (27 Nov 2026): "Is there more we can show? It's a different path which might lead to new places,
after all."

## The four directions, in the order of rank

### 1. The ladder `1, α, α², α³, …`

- Present: weight `1` (the lattice's theta series), `α` (the curve), `α²` (the surface `E × E`).
- Next rungs: `Σ αᵏ·q^{N(α)}`, the transcendental part of `Hᵏ(Eᵏ)`.
- The corpus has the Hodge classes of `Eⁿ` counted in Lean (S51 stage 10, S52). This supplies the other half: what
  is not a Hodge class, at every `n`, as an explicit theta series.
- That is the Tate conjecture for powers of a CM curve, prime by prime, with the reason visible. It leads with the
  owner's base case, "four curves give everything".

### 2. BSD at 27 and 32 with the inputs removed

- For 11a1 the BSD statement in the corpus rests on four named inputs, modularity among them.
- For 27a3 rank 0 is in Lean already (S52), and modularity now costs nothing.
- The curve's `L`-function is a sum over the hexagonal lattice, and Kronecker's formula at `ρ` is in the corpus
  (`kronecker_at_rho`). So `L(E, 1)/Ω` becomes a lattice computation to attempt exactly.
- A BSD formula for one curve with fewer assumptions than the corpus has for 11a1. Whether the `L`-value step goes
  through in our machinery is not yet known: it is to be attempted.

### 3. All the CM eta quotients at once

- Levels 36, 64 and 144 have the same shape over the same two lattices.
- One uniform theorem ("the curve is its lattice's theta series with the point as weight") in place of five separate
  ones.

### 4. The weight-1 rung as Dedekind's zeta

- The count of hexagonal lattice points is `6Σ_{d ∣ N} χ₋₃(d)`, which is `ζ·L(χ₋₃)`, the zeta function of `ℚ(ω)`.
- Proved by our bijections, this puts the owner's eta–zeta ladder in Lean from bottom to top at `ρ` (and at `i`
  with `4Σ_{d ∣ N} χ₋₄(d)`).

### The limit of the path

Non-CM curves such as 11a1 and 37a1 are not reached: their forms are not theta series of a plane lattice, so the
point count has nothing to count. This is the place to ask the owner before calling anything a wall.

## What to lead with

Direction 1, presented as one ladder with directions 3 and 4 as its sides and direction 2 as its application. It is
the owner's own framing; it joins the Hodge thread to the eta thread; each rung is a theorem a reader can check.

## Stages

**Stage 0. State and calibration.** `[script]`, short. Extend `scripts/numerics/s54_level27.py` (or a new
`s56_ladder.py`, under two minutes): for `k ≤ 6` at both tori, `F_k = Σ αᵏ·q^{N(α)}` over the curve's lattice points
(`1 + 3ℤ[ω]`; the level-32 points with their sign), its expression in `P`, `φ`, `ψ`, `A₁`, `A₂`, Jacobi's `J`, and the
trace identity for `Hᵏ(Eᵏ)` at primes below 400. Record which `k` vanish identically (odd `k` at `ρ` not divisible
by… to be found) and the pattern.

**Stage 1. The ladder at `ρ`.** `[Lean]`.
- (a) `α³` at `ρ`: the series, its coefficients on `heckeFibre N`, the value at a prime (`π³ + π̄³ = a³ − 3pa`), and
  the trace of Frobenius on the corresponding piece of `H³(E³)`.
- (b) The general rung: for every `k`, `c_k(p) = πᵏ + π̄ᵏ` as a polynomial in `a` and `p` (the Dickson / Chebyshev
  recurrence `c_{k+1} = a·c_k − p·c_{k−1}`), from the fibre `(a, ±d)`; the theta series `Σ αᵏ q^{N(α)}` defined on
  `heckeFibre` directly (`ser` with weight `Re αᵏ` in the coordinates `(A, B)`).
- (c) Which of these series are products of the forms in hand (as `α²` is `η(3z)²η(9z)²·Θ_hex(3z)`): find and prove
  the product formulas that exist; record the ones that need a new one-variable series.

**Stage 2. The ladder at `i`.** `[Lean]`. The same for `ℤ[i]`: restate `coeff_eta32Series` as a lattice series over
`ℤ[i]` in the `LatticeSeries` language, then (a)–(c).

**Stage 3. The Hodge reading.** `[Lean]` where the corpus has the objects, `[hand]` for Künneth. For `Eⁿ`
(`n ≤ 4` at least): `tr(Frob | Hⁿ(Eⁿ))` = (number of Hodge classes, from S51/S52's counts)·`p^{n/2}` with their
characters + the rungs `c_k(p)·p^{(n−k)/2}` with multiplicities. State it against the S51 counts
`C(n, n/2)²`-type numbers already in Lean; relate to "four curves give everything" and to S48's `E_i⁴`.

**Stage 4. The weight-1 rung as Dedekind's zeta.** `[Lean]`.
- (a) `#{X² + 3Y² = 4N} = 6Σ_{d ∣ N} χ₋₃(d)` and `#{m² + n² = N} = 4Σ_{d ∣ N} χ₋₄(d)`. Search first: TauCeti's
  `ThetaSeries/A2.lean` has the first for its own `Θ_{A₂}` by Sturm; Mathlib has sums of two squares. Either compare
  `thetaHex` with TauCeti's form, or prove the count by our own route (multiplicativity on the lattice).
- (b) The Dirichlet series: `Σ r(N) N^{−s} = 6ζ(s)L(s, χ₋₃)`, against the corpus's `Dedekind/` and `Zeros/` files.

**Stage 4, continued. The `L`-function of a rung** (added 27 Nov 2026 on the owner's word: "it's like zooming out a
level. Add it please"). Zeta is in the picture twice: ring 0 is `ζ_{ℚ(ω)}`, and each of the four curves, pinned at 1
at every prime, is a factor `ζ(s − 1)` or `L(s − 1, χ₋₃)`. One level out, every rung `k` has
`L(ψᵏ, s) = Σ_N M_k(N)·N^{−s}`, and the inversion `τ ↦ −1/τ` continues it.
- (c) **The factorisation.** `L(H²(E_ρ × E_ρ), s) = ζ(s − 1)³·L(s − 1, χ₋₃)·L(ψ², s)` as an identity of Euler
  factors at every prime `p ≠ 3` (from `trace_H2_curve27` and the determinant, not only the trace), and the same at
  `i` (`[script]` today, `s54_cm_ladder.py`). State Tate's count: order of pole at `s = 2` = number of curves.
- (d) **The Dirichlet series of a rung.** `L(ψᵏ, s)` as the series of the moments `M_k(N)` on `heckeFibre`; its
  Euler product from multiplicativity of the lattice sum (unique factorisation in `ℤ[ω]`, or the recurrence
  `c_{n+1} = a·c_n − p·c_{n−1}` at prime powers); absolute convergence for `Re s > 1 + k/2`.
- (e) **The continuation.** `Λ(ψᵏ, s)` as the Mellin transform of `F_k`; the functional equation `s ↔ k + 1 − s`
  from the inversion of the theta series (Poisson summation on the lattice; for `k = 1, 2` from the modularity of
  the eta quotient, `eta27Form`). Search first: TauCeti has `NumberTheory/LFunctions/Grossencharacter/` (Hecke's
  theta on the imaginary axis), `ModularForms/LFunction`, `ThetaSeries/Inversion.lean`, and the corpus has Hecke
  non-vanishing on `Re s ≥ 1` (S42); Mathlib has `ModularForms/LFunction.lean`. Reuse and cite.
- (f) **The two symmetries.** The local one: `α ↦ p/α = ᾱ`, inversion in the circle of radius `√p`, as the
  functional equation of the local factor. The global one: the owner's shear `τ ↦ τ + b` (a twist by a character:
  the term of norm `N` is multiplied by `e^{2πi·bN}`) and the inversion, generating the modular group.
- (g) **What it says about primes** (statement and lead only): non-vanishing on the edge gives equidistribution of
  the angles of the lattice points above the primes (Hecke). Relate to the corpus's S42 statement; check which
  characters it covers. No claim on the Riemann hypothesis for these `L`-functions; the proof certified on
  21 Nov 2026 covers Dirichlet `L`-functions only.
Stage 4(e) at `k = 1` is the `L`-function that stage 6(b) evaluates at `s = 1`.

**Stage 5. All the CM eta quotients.** `[Lean]`. Levels 36 (`η(6z)⁴`, `y² = x³ + 1`), 64 (`η(8z)⁸/(η(4z)²η(16z)²)`,
`y² = x³ − 4x`), 144 (`η(12z)¹²/(η(6z)⁴η(24z)⁴)`, `y² = x³ − 1`): check the list and the curves against a source
(Martin; Martin–Ono) before use. Each: the lattice series, the trace by the Jacobi sums of S54 with the twist, the
closing edge. Then the uniform statement.

**Stage 6. BSD at 27 (and 32).** Attempt.
- (a) The statement: BSD for 27a3 in TauCeti's form (as `birchSwinnertonDyer_11a1`, S48), with its inputs listed;
  discharge modularity (`modularity_curve27`) and rank (S52).
- (b) `L(E, 1)/Ω` exactly, from the lattice sum: `L(E, s) = Σ_{α ≡ 1 (3)} α·N(α)^{−s}`, an Eisenstein–Kronecker
  value at `ρ`. Objects in the corpus: `kronecker_at_rho`, the Epstein zeta of S45, `Zeros/EisensteinLattice.lean`.
  Construction sheet first; then attempt.
- (c) Torsion, Tamagawa numbers, the period: as S48 stage 12 did at 11.
- Record exactly which inputs remain.

**Stage 7. The package and the entry.**
- `docs/S56-PACKAGE.md` for readers outside the project: the ladder as one picture, the theorems with Lean names,
  the method, what is open.
- A Palomar entry, prepared and not submitted: `Challenge.lean` with Mathlib definitions only (the point count
  `p − #{y² + y = x³}` against the coefficient of `X·P(X³)²·P(X⁹)²`), bridge lemma to `frobeniusTrace`,
  `Solution.lean`, `comparator.json`, `formalization.yaml` (sources checked, not from memory), comparator timed.
  Submission, promotion to a public repository and any "first" claim wait for the owner.
- DICTIONARY entries, ROADMAP row S56, HODGE-STATUS section.

## Not in scope

Non-CM curves; any claim of progress on the Tate, Hodge or BSD conjectures (these are instances, classical, proved
here by a particular route); submission or outreach.
