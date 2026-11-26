# S51. Two rank ladders, points and cycles, with the eta quotient at every prime level

Status: **plan on the owner's word, 26 Nov 2026 (evening)**: "So with BSD we'd be looking at pushing to a higher rank,
right? I believe we had success with this in the original corpus using the same approach, you can verify numerically
first. For Hodge, I believe the goal is the same. So anything we can add here which brings us closer to the above, is
good. Include the Eta Quotient too please yes, since it's an ingredient which might add some support to the higher
level structure of the space of cusp forms. Write the plan for the next batch, let's be optimistic and continue, making
sure not to leave any implications un-pursued, since we need to do due diligence here. Prepare it as a Ralph Loop."

Numbering: S49 (spinors and Hilbert spaces) and S50 (Mathieu at level 11) are proposed rows, staging not agreed. This
batch is S51. Brief: `docs/RALPH-S51.md`; state: `docs/S51-PROGRESS.md` (created in stage 0).

## 1. The idea

Deligne's cycle-class diagram (Carlson 1980; Bloch 1984; Beilinson 1985; `[memory]`, to be read in stage 0) has two
columns. On the left, null-homologous cycles map to extension classes (`Ext¹`); for a curve and `k = 1` these are the
points of the Jacobian, and the conjecture of Birch and Swinnerton-Dyer says that **the rank of `E(ℚ)` is the order
of the zero of `L(E, s)` at the centre `s = 1`**. On the right, cycles modulo homology map to Hodge classes (`Hom`);
Tate's form of the conjecture says that **the rank of the algebraic classes in `H^{2k}` is the order of the pole of
`L(H^{2k}, s)` at the edge `s = k + 1`** (S41: poles count cycles; S48: zeros count points). Both are statements
"rank = order of an L-function". S48 built the objects at both corners at the bottom rung. S51 climbs both ladders.

| Rung | BSD: points, zeros at the centre | Tate and Hodge: cycles, poles at the edge |
|---|---|---|
| 0 | 11a1: rank 0, `L(E, 1)/Ω = 1/5` (S48) | `E × E′` non-isogenous: `ρ = 2`, no pole of `L(E ⊗ E′, s)` at `s = 2` |
| 1 | 37a1: rank 1, `L′(E, 1) = Ω·ĥ(P)`; Heegner points (S48 8(b)) | `E × E`, `E` without CM: `ρ = 3`, a simple pole |
| 2 | 389a1: rank 2, the zero of `L(E, 1)` not forced by the sign | `E_i × E_i` over `ℚ(i)`: `ρ = 4`, a double pole (the four curves) |
| 3 | 5077a1: rank 3, the zero of `L′(E, 1)` not forced by the sign | codimension 2: `H⁴(Eⁿ)`, rank `n²(n² − 1)/12` for `E` without CM |
| beyond | rank `≥ 2`: no construction of points from special points is known | Weil classes, not products of divisors (Markman; Schoen; CS1, CS2) |

The rungs on the left all have prime conductor, so the eta quotient `(η(z)/η(pz))^{r_p}` of track E lives at each of
them; it governs the torsion side (the cuspidal group, the Eisenstein ideal), and the rank lives off it (Mazur).

## 2. The probe (done 26 Nov 2026, `scripts/numerics/rank_ladder_probe.py`)

What the June corpus had (fugue `bsd.py`, audited in `Fugue/02-threads/number-theory.md` §4.8): `a_n` from point
counts and `L(E, 1)` with the sign `w`, hence the analytic ranks, including the zero at 389a1 that `w = +1` does not
force (the audit confirmed it to 41 digits). The leading coefficients `L^{(r)}(1)/r!` were first printed by the Fugue
audit (2026). Heights, regulators, `Ω` and the comparison of the two sides were not in June: a fork's scan of the June
files (26 Nov 2026) found June's BSD and Hodge Lean to be cited propositions or true by construction (16 and 7
`sorry`). So nothing in June needs vindicating, and the S48 machinery is new. The probe repeats the `L`-side and checks
the other side of the formula, `Ω·R·∏c_p·|Ш|/|T|²` with `Ω` from TauCeti's definition and `R` from
canonical heights of explicit points (`h(P) = lim h_x(2ⁿP)/4ⁿ`, nine doublings):

| Curve | Rank | Zero not forced by the sign | `L^{(r)}(1)/r!` | `Ω·R·(rest)` | Agreement |
|---|---|---|---|---|---|
| 11a1 | 0 | none | `0.253841860855911` | `Ω/5` | `2·10⁻³¹` |
| 37a1 | 1 | none | `0.305999773834052` | `5.98691729246·0.0511114082` | `1.7·10⁻⁹` |
| 389a1 | 2 | `L(E, 1) = −2·10⁻²⁷` | `0.759316500288427` | `4.98042512171·0.15245938` | `5·10⁻⁶` |
| 5077a1 | 3 | `L′(E, 1) = 9·10⁻²⁸` | `1.7318499001193` | `4.15168798309·0.41714303` | `1.3·10⁻⁶` |

The audit's leading coefficients are confirmed to all digits it printed. The remaining differences are the error of
nine doublings (order `4⁻⁹`); stage 2 replaces them by a convergent algorithm. One finding: the three points
`(−3, 0), (−2, 3), (−1, 3)` of 5077a1 span a subgroup of **index 2** (their regulator is exactly 4 times that of the
basis `(−3, 0), (−1, 3), (0, 2)`): the regulator detects saturation, and BSD would be off by a factor 4 without it.

## 3. What the libraries give (scanned 26 Nov 2026; re-scan in stage 0)

- **TauCeti** (pin `522d48f`): `MordellWeil/FinitelyGenerated.lean` (`fg_point_of_numberField`: `E(K)` is finitely
  generated, so `finrank` is the rank); `MordellWeil/RankBound.lean` (`pow_rank_le_card_selmerGroup₂`,
  `pow_rank_add_one_le_prod`: the rank bounded by a 2-Selmer group); **`MordellWeil/WorkedExamples/X3SubXAddOne/`**
  (`finrank_point_curveX3SubXAddOne`, `nonempty_addEquiv_int_point_curveX3SubXAddOne`: an exact rank, `E(ℚ) ≅ ℤ`, by
  2-descent: the template for track R); `MordellWeil/WorkedExamples/Curve37a1.lean` (`(0, 0)` of infinite order,
  `finrank_point_curve37a1_pos`); `CanonicalHeight/`, `MordellWeil/Regulator/`; `GaloisCohomology/Selmer/`;
  `NumberTheory/ModularForms/EisensteinIdeal/CuspidalIndex.lean` (`cuspidalIndex P = (P − 1)/gcd(P − 1, 12)`; the
  theorem that it is the order of `[0] − [∞]` is not proved there).
- **Mathlib**: `NumberTheory/ModularForms/DedekindEta.lean` (`logDeriv_eta_eq_E2`: `η′/η = (πi/12)·E₂`, level 1);
  `Discriminant.lean` (`Δ = η²⁴`). TauCeti: the corrected Eisenstein series `correctedE2 N` (constant term `1 − N`,
  used in `ElevenFive/Congruence.lean`).
- **Ours**: S48 `EtaQuotient.lean` (`(η(z)/η(11z))¹²` on `Γ₀(11)`, `u(z)q⁵ → 1`, the Fricke relation),
  `EtaCongruence.lean`, `BSD11.lean`, `Torsion11.lean`, `Tamagawa11.lean`, `PointExtension.lean`; `ElevenFive/`
  (`newform11_modEq_sigmaStar`); `Manin/LevelN.lean`; `RankinSelberg/SymSquare11.lean`; S41 (poles of `L(H⁴)`); S43
  (four curves), S47 (`endoGraph`, Lefschetz against Hodge), S48 stage 10 (`J₀(23)`, Picard number 2 by Frobenius).

## 4. The tracks

### E. The eta quotient at every prime level (the owner's ingredient; first)

- **E1** `[Lean]`. For every `N ≥ 1`: `logDeriv (z ↦ η(z)/η(Nz)) = (πi/12)·(E₂(z) − N·E₂(Nz))`, from
  `logDeriv_eta_eq_E2` and the chain rule. At `N = 11`, with the power 12: `logDeriv u = πi·correctedE2 11`. This is
  the arrow from the divisor side (the cusp class of order 5) to the Eisenstein side (`a(n) ≡ σ*(n) mod 5`).
- **E2** `[Lean]`. For every `N`: `Δ(z)/Δ(Nz)` is invariant under `Γ₀(N)` (no multiplier: `Nγz = γ′(Nz)` with
  `γ′ ∈ SL(2, ℤ)`), has no zero or pole on `ℍ`, and `q^{N−1}·Δ(z)/Δ(Nz) → 1`. For prime `p` its divisor is
  `(p − 1)((0) − (∞))`.
- **E3** `[Lean]` where reachable. The root `(η(z)/η(pz))^{r_p}`, `r_p = 24/gcd(12, p − 1)` (even, so that
  `p^{−r_p}` is a square: Ligozat's criterion, `[memory]`), with divisor `n_p((0) − (∞))`,
  `n_p = r_p(p − 1)/24 = (p − 1)/gcd(12, p − 1) = cuspidalIndex p` `[hand]`: `n_p = 5, 11, 3, 97, 423` at
  `p = 11, 23, 37, 389, 5077` (`r_p = 12, 12, 2, 6, 2`). S48 proved invariance at 11 through the multiplier of `η²`
  (`etaSq_smul`, `etaSqExp_conjScale`: the two multipliers differ by a 6th root of 1); the same route at every prime
  needs the ratio to be a root of 1 of order dividing `r_p/2`. Otherwise construction sheet CS-E.
- **E4** `[script]`. The split of `S₂(Γ₀(p))` at `p = 11, 23, 37, 389` (Manin symbols; Hecke matrices): the
  Eisenstein-congruent part modulo `n_p` (where the cuspidal torsion lives; rank 0 by Mazur, `[memory]`) and the part
  of the rank-`r` curve, which is not Eisenstein-congruent (at 37: `a₂(37a) = −2 ≢ 1 + 2 (mod 3)`; at 389 modulo 97).
  Exact `L(E, 1)/Ω` from modular symbols: `1/5` at 11, `0` at 37 (forced), **`0` at 389 exactly** (the genuine zero,
  as a rational number).
- **E5** `[source]`, then `[script]`. Eta quotients spanning spaces of cusp forms (Rouse and Webb 2015, `[memory]`):
  which `S₂(Γ₀(N))` on the ladder are spanned by eta quotients; the eta products of `M₂₄` cycle shapes are the bridge
  to S50.

### R. The BSD ladder (points)

- **R0** `[script]`. The probe, made exact where possible and convergent elsewhere: canonical heights by Silverman's
  algorithm (1988, `[memory]`) or by local heights, to 25 digits; the root numbers checked by the functional equation;
  `Ω` on both components; saturation of the bases (index 1) by the height pairing.
- **R1** `[Lean]`. **Rank 0 for 11a1 by 2-descent**, on TauCeti's template (`X3SubXAddOne/Rank.lean`): the cubic
  `X³ − 4X² − 160X − 1264` (from `(2y + 1)² = 4x³ − 4x² − 40x − 79`, `X = 4x`), its field, the 2-Selmer group. Then
  `BSDInputs11` loses `rank`: **BSD for 11a1 from three inputs** (modularity, Manin constant 1, `Ш` trivial). If the
  field arithmetic is out of reach, construction sheet CS-R1 with what is missing.
- **R2** `[Lean]`. Lower bounds by independence: `r ≤ finrank ℤ E(ℚ)` for 37a1, 389a1, 5077a1 (`r = 1, 2, 3`). The
  certificate: the images of the basis in `∏_{p ∈ S} E(𝔽_p)/2E(𝔽_p)` are independent over `𝔽₂`; with trivial torsion,
  a relation with coprime coefficients would give a relation modulo 2.
- **R3** `[Lean]`. Exact ranks: upper bounds by 2-descent on the same template (37a1 first). With R2: **`E(ℚ) ≅ ℤ^r`**.
- **R4** `[Lean]`. The analytic half at higher rank, without circularity. For a cusp form of level `N` that is an
  eigenform of the Fricke involution, the functional equation and the sign `w`; `w = −1 ⇒ L(f, 1) = 0` (general
  level, generalising `ElevenFunctionalEquation`). Then the order-of-vanishing half of TauCeti's statement for 37a1
  from modularity and `L′(1) ≠ 0` as inputs, or `L′(1) > 0` proved by a tail bound. **Not done**: a leading-term
  theorem at rank `≥ 1` with the regulator as an input (that input would be the conclusion).
- **R5** `[script]`, construction sheet CS-R2. Rank two by special cycles: the Heegner points of 389a1 are torsion
  for every `K` (`L′(E/K, 1) = L′(E, 1)L(E_D, 1) = 0`), checked numerically; what a pair of points would need (CS3 of
  S48: a zero-cycle on `E × E`); the diagonal cycle of Gross–Kudla–Schoen on `X³` and its height
  (Gross and Kudla 1992, Yuan–Zhang–Zhang 2013, `[memory]`); the function-field theorem of Yun and Zhang (2017,
  higher derivatives as self-intersections, `[memory]`); Darmon's points and S48 8(c)'s geodesic periods. Graded,
  with no claim beyond the sources.

### T. The Tate and Hodge ladder (cycles)

- **T0** `[script]`. Poles count cycles. For pairs on the ladder (11a1 × 37a1, 11a1 × 11a1, 11a1 × 11a3 (5-isogenous),
  `E_i × E_i`), the mean of `a_p(E)a_p(E′)/p` over primes is the pole order of `L(E ⊗ E′, s)` at `s = 2` (Rankin;
  Selberg; prime number theorem for Rankin–Selberg, `[memory]`): 0, 1, 1, and 2 over the primes split in `ℚ(i)`. And
  `ρ` by Frobenius at two primes (S48 stage 10's method) against explicit divisors.
- **T1** `[Lean]`. `ρ(E × E′) = 2 + rank Hom(E, E′)` on complex tori: the Hodge classes of `H²(E × E′)` are the two
  diagonal classes and the graphs of the maps of lattices that intertwine the complex structures (the split; S47
  `endoGraph`). The ladder `ρ = 2, 3, 4` as Gram determinants; the graph of a 5-isogeny (the fives again). The top
  rung is in hand over `ℤ`: S43's `integralHodgeConjectureFor_EiEi` (the four curves span the Hodge classes of
  `E_i × E_i` over `ℤ`). T1 generalises it to `E × E′` and ties `θ = [E × 0] + [0 × E]` to S48's primitive `θ^c/c!`.
- **T2** `[script]` exact, `[Lean]` for small `n`. Codimension 2: `dim Hdg⁴(Eⁿ) = n²(n² − 1)/12` for `E` without CM
  (skew Howe duality, `[memory]`), and products of divisors span it; for `E_i` the count is larger, and still spanned
  (products of elliptic curves, Murasaki, Imai, `[memory]`). The poles of `L(H⁴(Eⁿ), s)` at `s = 3` by Frobenius.
- **T3** `[Lean]`, construction sheets. Beyond products of divisors: the Weil classes (S47, S48), Schoen's surfaces in
  coordinates (CS1, proposal K), the sixfold wall (CS2); the bridge from S47's coordinates to `X × X̂` (the seed
  `P₀` of `SemiregularTransport` as a member of the family).
- **T4** `[Lean]` if reachable. Exterior powers of Hodge structures (CS5, proposal I), so that the classes of T1–T3
  are `Hom`s in TauCeti's category.

### D. Due diligence (runs through)

- **D1. Named inputs.** Every hypothesis that stands for a theorem of the literature, in S41–S51, listed in
  `docs/S51-INPUTS.md` with three checks: not stronger than the theorem it names; true as Lean states it (numerically
  where it can be); witness lemmas (it can hold; it does not give the conclusion alone).
- **D2. Implications ledger.** `docs/S51-PROGRESS.md` keeps a table: each result, what it implies or suggests, and the
  status of each implication (pursued here, a later stage, a construction sheet, out of scope with the reason). At the
  end no row is blank.
- **D3. Sources.** Read and graded in `docs/S51-SOURCES.md`: Carlson 1980; Beilinson 1985; Bloch 1984; Mazur 1977
  (Eisenstein ideal); Ogg 1974/75; Tate 1966; Faltings 1983; Rankin 1939; Buhler–Gross–Zagier 1985 (5077a1);
  Gross–Zagier 1986; Kolyvagin 1988–89; Silverman 1988 (heights); Cremona 1997 (algorithms; generators); Gross–Kudla
  1992; Yuan–Zhang–Zhang 2013; Yun–Zhang 2017; Rouse–Webb 2015; Ligozat 1975; Murasaki 1969, Imai 1976; TauCeti's
  `X3SubXAddOne/Rank.lean`. Every `[memory]` above is regraded.
- **D4. Cold review.** Before the package: fresh reviewers, given the Lean statements and the package text but not
  this plan's conclusions, look for inputs that contain their conclusions, false inputs, statements weaker than their
  names, and overclaims. Findings fixed and listed.

## 5. The walls (what stays open, stated plainly)

- BSD is not known for any curve of rank `≥ 2`; no construction of independent points from special points is known in
  rank `≥ 2` over `ℚ` (Euler systems stop at analytic rank 1). The leading term at rank `≥ 1` involves the regulator,
  which no finite computation gives exactly.
- The finiteness of `Ш` is not known in rank `≥ 2`.
- The Tate conjecture for divisors on abelian varieties over number fields is a theorem (Faltings); in codimension
  `≥ 2` it is open, as is the Hodge conjecture for abelian varieties in general.

## 6. The queue

| # | Result | Track | Target |
|---|---|---|---|
| 1 | `logDeriv (η(z)/η(Nz))` for every `N`; `logDeriv u = πi·Ẽ₂` at 11 | E1 | `[Lean]` |
| 2 | The ladder, convergent: heights to 25 digits, roots, saturation | R0 | `[script]` |
| 3 | Poles count cycles: Rankin–Selberg means; `ρ` by Frobenius | T0 | `[script]` |
| 4 | Rank 0 for 11a1 by 2-descent; BSD for 11a1 from three inputs | R1 | `[Lean]` |
| 5 | `ρ(E × E′) = 2 + rank Hom`; the ladder `ρ = 2, 3, 4` | T1 | `[Lean]` |
| 6 | `Δ(z)/Δ(Nz)` on `Γ₀(N)`; the roots `(η(z)/η(pz))^{r_p}` at 23, 37 | E2, E3 | `[Lean]` |
| 7 | The split of `S₂(Γ₀(p))`; exact `L(E, 1)/Ω` by modular symbols | E4 | `[script]` |
| 8 | `r ≤ rank` for 37a1, 389a1, 5077a1 | R2 | `[Lean]` |
| 9 | Exact ranks by 2-descent | R3 | `[Lean]` |
| 10 | Codimension 2 on `Eⁿ` | T2 | `[script]`, `[Lean]` |
| 11 | The functional equation at level `N`; the analytic half for 37a1 | R4 | `[Lean]` |
| 12 | Rank two by special cycles | R5 | `[script]`, CS-R2 |
| 13 | Beyond products of divisors; the seed `P₀` | T3 | `[Lean]`, CS |
| 14 | Exterior powers of Hodge structures | T4 | `[Lean]` or CS5 |
| 15 | Eta quotients spanning cusp forms | E5 | `[source]`, `[script]` |

## 7. Construction sheets to open with

- **CS-R1.** The 2-descent for 11a1: the cubic field `ℚ(θ)`, its class group and units, the local images at 2 and 11;
  what TauCeti's template assumes (class number, the shape of `f`).
- **CS-R2.** Rank two: the objects (a pair of points; a zero-cycle on `E × E`; the Gross–Kudla–Schoen cycle), what
  height or `L`-value each would match, and where each construction fails over `ℚ`.
- **CS-E.** The eta multiplier at prime level: what Mathlib has for `η(γz)`, Dedekind sums, Ligozat's criterion.
- **CS-L37.** The newform of level 37 in Lean (not an eta product): theta series of ternary or quaternary forms
  (linked to S48's CS4, the weight-3/2 form at 37), or modular symbols with Eichler–Shimura.
- Carried from S48: CS1 (Schoen), CS2 (the sixfold), CS3 (rank two, now CS-R2), CS4 (weight 3/2), CS5 (exterior
  powers).

## 8. Implications already in view (seed of the ledger)

| From | Implication | Where |
|---|---|---|
| S48 `SemiregularTransport` fix | the seed `P₀ = X × X̂` must be a member of S47's family | T3 |
| S48 `BSDInputs11` | rank 0 is provable (TauCeti's descent); `Ш[2]` from the same Selmer group | R1 |
| S48 Eisenstein congruence mod 5 | the eta quotient's log-derivative is the Eisenstein series | E1 |
| S48 cusp class of order 11 at 23 | the root `(η(z)/η(pz))^{r_p}` at every prime, divisor `cuspidalIndex p` | E3 |
| Probe: index 2 at 5077a1 | saturation must be checked at every rung | R0 |
| Probe: genuine zeros at 389, 5077 | exact vanishing by modular symbols at 389 | E4 |
| `τ ≡ a_n (mod 11)` (M₂₄ twining) | eta products of cycle shapes at other levels | E5, S50 |
| June scan (fork, 26 Nov 2026) | June carried only `L`-values from point counts and `η(z)²η(11z)²`; S48's machinery is new | package (provenance) |
| S43 `integralHodgeConjectureFor_EiEi` | the integral statement at every rung of T, not only over `ℚ` | T1 |
| Proposal: rank 0 from `L(E, 1) ≠ 0` and Kolyvagin | out of scope: it hides modularity and the Heegner-point inputs behind one citation, for no gain over 2-descent | R1 (reason recorded) |
| Proposal: prove `η(z)²η(11z)²` is the newform | already done (`LevelEleven.exists_newform`) | none |
| S41, S48 stage 10 | poles count cycles at every rung of T | T0 |
