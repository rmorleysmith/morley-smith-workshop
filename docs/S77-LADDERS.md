# S77: the four ladders, a parallel push (7 December 2026)

The owner asked on 7 Dec for a review of where the corpus stands on Hodge, BSD, Navier–Stokes and Yang–Mills, and
for a parallel push on whatever can be filled out. The review is `REVIEW-2026-12-07.md`. This file is the account of
the push: five lanes, each in its own new folder or file, written by subagents and reviewed and committed by the main
session. Every result is in Lean with standard axioms unless marked otherwise. `[memory]` marks a classical statement
recalled, not re-read.

| Lane | Where | Target | State |
|---|---|---|---|
| A | `TauTrack/YangMills/` | two-dimensional `SU(2)` Yang–Mills as a toy model | done (§A) |
| B | `TauTrack/Braiding/WeilOwn.lean` | our own Weil operator, replacing the PaperLib copy | built; swap in progress |
| C | `TauTrack/BSDLadder/` | BSD items 1–3 of the review §1.1 | running |
| D | `TauTrack/HodgeSeed/` | Hodge (a): the seed hypothesis at `k = 2` | done (§D) |
| E | new files in `Braiding/`, `Zeros/`, `GenusTwo/` | small fills that discharge named inputs | running |

The Navier–Stokes fills (Galerkin existence, local existence for the dyadic model) went to the S73 session.

## A. Two-dimensional `SU(2)` Yang–Mills (`TauTrack/YangMills/`)

Four files, 604 lines.

**Normalisation.** By Migdal (1975) and Witten (1991) `[memory]`, the partition function on a closed surface of genus
`g` and area `A` is `Σ_R (dim R)^{2−2g} e^{−(e²A/2)C₂(R)}`. For `SU(2)` the spin-`j` representation has dimension
`n = 2j + 1` and `C₂ = (n² − 1)/4`. With `t = e²A/8`:

`Z_g(t) = Σ_{n≥1} n^{2−2g} e^{−t(n²−1)} = e^t F_g(t)`, where `F_g(t) = Σ_{n≥1} n^{2−2g} e^{−tn²}`.

### A.1 Partition function and weak coupling (`Partition.lean`)

- `summable_ymTerm`: the series converges for every `g` and `t > 0`. `summable_ymTerm_of_two_le`: for `g ≥ 2` it also
  converges at `t = 0`.
- `partitionFn_eq`: `Z_g = e^t F_g`.
- `tendsto_partitionFn_zeta`: **for `g ≥ 2`, `Z_g(t) → ζ(2g − 2)` as `t → 0⁺`**, by Tannery's theorem.
- `tendsto_partitionFn_bernoulli`: the limit is `(−1)^g 2^{2g−3} π^{2g−2} B_{2g−2}/(2g − 2)!`.
- `tendsto_partitionFn_two`, `tendsto_partitionFn_three`: the limits `π²/6` and `π⁴/90`.

Witten's theorem `[memory]` identifies this limit with the symplectic volume of the moduli space of flat `SU(2)`
connections, `Vol(M_g) = 2ζ(2g − 2)/(2π²)^{g−1}`. The identification is cited, not formalised.

### A.2 The Mellin transform in the area (`Mellin.lean`)

- `mellin_heatSum`: **`∫₀^∞ t^{s−1} F_g(t) dt = Γ(s)ζ(2s + 2g − 2)`** for `Re s > 0` and `Re s > (3 − 2g)/2`.

The brief asked for `Re s > (3 − 2g)/2` alone. For `g ≥ 2` that is not enough: `F_g(t) → ζ(2g − 2) ≠ 0` as `t → 0⁺`,
so the integrand is integrable at `0` only for `Re s > 0`. For `g = 0, 1` the second condition implies the first. The
proof is Mathlib's `hasSum_mellin`, the method of S73's `mellin_heatMoment` (`S73/LatticeEpstein.lean`).

### A.3 The torus: theta and its inversion (`Torus.lean`)

- `partitionFn_one_eq_jacobiTheta`: **`Z_1(t) = e^t(θ(it/π) − 1)/2`**, with Mathlib's `jacobiTheta`.
- `tsum_int_exp_sq_inversion`: **`Σ_{n∈ℤ} e^{−tn²} = √(π/t) Σ_{m∈ℤ} e^{−π²m²/t}`**, through S73's
  `jacobiTheta_I_inv` (Poisson summation).
- `partitionFn_one_instanton`: `Z_1(t) = e^t(√(π/t) Σ_m e^{−π²m²/t} − 1)/2`.
- `tendsto_sqrt_mul_partitionFn_one`: `√t·Z_1(t) → √π/2` as `t → 0⁺`.

The left side of the inversion is the sum over representations, which converges fast at strong coupling. The right
side is the sum over classical solutions with weights `e^{−π²m²/t}`, which converges fast at weak coupling. On the
torus, this strong/weak duality of two-dimensional Yang–Mills is Jacobi's inversion of `θ`. Witten's instanton
expansion in every genus (1992) `[memory]` is not formalised.

### A.4 Verlinde numbers (`Verlinde.lean`, stretch)

`V_g(k) = ((k + 2)/2)^{g−1} Σ_{j=1}^{k+1} sin(πj/(k + 2))^{2−2g}` counts the conformal blocks of `SU(2)_k` in genus
`g` (Verlinde 1988 `[memory]`).
- `verlinde_one`: `V_1(k) = k + 1`.
- `verlinde_level_one`: `V_g(1) = 2^g`.
- `verlinde_level_two`: `V_{m+1}(2) = 2^{2m+1} + 2^m`.
- `verlinde_level_four`: `V_{m+1}(4) = 2·12^m + 2·4^m + 3^m`.
- `verlinde_zero_level_two`, `verlinde_zero_level_four`: `V_0 = 1`.

As `k → ∞`, `V_g(k) ~ (k + 2)^{3g−3}·2ζ(2g − 2)/(2π²)^{g−1}`, Witten's volume again. So the same `ζ(2g − 2)` is the
weak-coupling limit of `Z_g` and the semiclassical limit of the quantum count. This is stated in the docstring only.
Not done: `V_0(k) = 1` for every `k`, which needs `Σ_j sin²(πj/(k + 2)) = (k + 2)/2`; and level 3, since `sin(π/5)` is
not in Mathlib's table.

### A.5 Where it joins the corpus

- `SU(2)₁` is the semion (STRUCTURES 1.85, 1.133), and `V_g(1) = 2^g` is the number of its genus-`g` blocks: the
  dimension of the Weil representation on `(ℤ/2)^g`.
- The torus partition function is the one-dimensional case of S73's heat trace `θ³` of `ℤ³` (1.110). Its inversion is
  Jacobi's theta inversion, which 1.101 reads as a Weil `S`.
- The Mellin transform is the same `Γ(s)ζ(…)` as S45's Epstein zeta and S73's shell moments, with `ℤ` in place of `ℤ³`
  and the weight `n^{2−2g}` in place of `r₃(n)`.

**Searched first** (7 Dec 2026): octo over all corpora for Yang–Mills partition functions and Verlinde numbers found
nothing. A grep of TauCeti found Atiyah–Bott and gauge-group geometry, but no partition function.

## D. The seed of the Weil family at `k = 2` (`TauTrack/HodgeSeed/SeedDischarge.lean`)

S52's `weil_algebraic_on_weilFamily` makes the Weil classes algebraic on every member of the Weil family from two
inputs: S48's `SemiregularTransport`, and a seed hypothesis
`hseed : weilRe k k ∈ Alg (seedP Z₀) ∧ weilIm k k ∈ Alg (seedP Z₀)`.

**What is true.** `Alg` is a parameter, so `hseed` cannot hold for every `Alg` (for `Alg = ∅` the transport holds
and `hseed` fails: S48's `semiregularTransport_empty`). What holds is a statement about the seed itself: there the
Weil classes are products of divisor classes. So `hseed` holds for every `Alg` that contains those products.

**In Lean** (466 lines, standard axioms):
- `IsDivisorForm d P E`: a real alternating form of Riemann type for the member `P` and rational on `K`-points,
  `K = ℚ(√−d)`. By Appell–Humbert `[memory]` these are the classes of `NS ⊗ ℚ`.
- `isDivisorForm_formRe`, `isDivisorForm_formIm`, `isDivisorForm_formMix`: at every seed, `Ω(Re, Re)`,
  `d⁻¹Ω(Im, Im)` and `(√d)⁻¹(Ω(Re, Im) + Ω(Im, Re))` are divisor classes. In `K`-coordinates the seed is `X × X`,
  and the three are `p₁*Θ`, `p₂*Θ` and `m*Θ − p₁*Θ − p₂*Θ` `[hand]`: S48's `A`, `B`, `π` up to factors.
- `weilForm_two`: `det_K = −½·Ω_ℂ ∧ Ω_ℂ` on `ℂ^{2⊕2}`, the Pfaffian identity, through TauCeti's `det_fin_four`.
- `weilRe_two_eq`, `weilIm_two_eq`: `Re det = −½(R ∧ R − M ∧ M)` and `Im det = −½(R ∧ M + M ∧ R)`, with
  `R = formRe − formIm` and `M = formMix`. This is S48 stage 6(a)'s `(B − dA + √−d·π)²/2`, now in the coordinates
  where the transport is stated.
- `weil_mem_divisorProducts`: **at every seed and every `d > 0`, both Weil classes lie in the real span of products
  of two divisor classes.**
- `divisorProducts_le_hodge`: such products are Hodge classes at every invertible member.
- `hseed_two`; `weil_algebraic_on_weilFamily_two` and `weil_algebraic_on_seedFamily_two`: S52's theorems at `k = 2`,
  with `hseed` replaced by `hAlg : divisorProducts d (seedP Z₀) ⊆ Alg (seedP Z₀)`.
- `weilFamily_two_hypotheses_hold`: a witness that the hypotheses hold together, with the Hodge classes as `Alg`.

`hAlg` does not mention the Weil classes. It holds for the real span of the classes of algebraic cycles: the class of
an intersection of divisors is the product of their classes (Fulton ch. 19 `[memory]`). The input with content left
is `SemiregularTransport`, Markman's theorem at `k = 2` `[memory]`.

**Why `Alg` is not the divisor products.** The brief suggested taking `Alg` to be the products of divisor classes.
For that `Alg` the transport is false: a general member of the family has `End⁰ = K` and Néron–Severi rank one, and
its Weil classes are not in the span of `θ²` (Weil 1977; van Geemen 1994 `[memory]`). Products of divisors stop at the
seed (HODGE-STATUS §7); the transport is what carries the Weil classes beyond them.

**Route.** The identity is proved directly in the coordinates of S48's `MarkmanShape.lean`. S52's
`spInvariants_four_eq_span` and `MaskBridge` were not needed, and S48's `WeilHodge.lean` is not imported, so its
`weilRe` never meets MarkmanShape's and nothing was renamed.

