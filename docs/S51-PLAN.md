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

Deligne's cycle-class diagram (the sequence `0 → J^p → H^{2p}_D(ℤ(p)) → Hg^p → 0` and its compatibility with the
Abel–Jacobi map: Esnault–Viehweg §7, `[source, P]`, crediting El Zein–Zucker 1984 and Beilinson 1985; `Ext¹` in mixed
Hodge structures: Carlson 1980, `[source, S]`; `docs/S51-SOURCES.md` §3) has two
columns. On the left, null-homologous cycles map to extension classes (`Ext¹`); for a curve and `k = 1` these are the
points of the Jacobian, and the conjecture of Birch and Swinnerton-Dyer says that **the rank of `E(ℚ)` is the order
of the zero of `L(E, s)` at the centre `s = 1`**. On the right, cycles modulo homology map to Hodge classes (`Hom`);
Tate's form of the conjecture says that **the rank of the algebraic classes in `H^{2k}` defined over the base field
is the order of the pole of `L(H^{2k}, s)` at the edge `s = k + 1`** (over a number field; `[source, S]`, Milne's
account of Tate's Conjecture 2) (S41: poles count cycles; S48: zeros count points). Both are statements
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
  the character `(p^{−r_p}/d)` is trivial: the criterion of Newman and Gordon–Hughes, `[source, S]`, in TauCeti as
  `etaQuotient_slash_eq_smul`; Ligozat's Prop. 3.1.1 is the weight-2 case, `[source, P]`), with divisor `n_p((0) − (∞))`,
  `n_p = r_p(p − 1)/24 = (p − 1)/gcd(12, p − 1) = cuspidalIndex p` `[hand]`: `n_p = 5, 11, 3, 97, 423` at
  `p = 11, 23, 37, 389, 5077` (`r_p = 12, 12, 2, 6, 2`). S48 proved invariance at 11 through the multiplier of `η²`
  (`etaSq_smul`, `etaSqExp_conjScale`: the two multipliers differ by a 6th root of 1); the same route at every prime
  needs the ratio to be a root of 1 of order dividing `r_p/2`. Otherwise construction sheet CS-E.
- **E4** `[script]`. The split of `S₂(Γ₀(p))` at `p = 11, 23, 37, 389` (Manin symbols; Hecke matrices): the
  Eisenstein-congruent part modulo `n_p` (where the cuspidal torsion lives: the class of `(0) − (∞)` has order `n_p`, Ogg 1973; it generates the rational
  torsion, and the Eisenstein quotient has rank 0, Mazur 1977; `[source, S]`) and the part
  of the rank-`r` curve, which is not Eisenstein-congruent (at 37: `a₂(37a) = −2 ≢ 1 + 2 (mod 3)`; at 389 modulo 97).
  Exact `L(E, 1)/Ω` from modular symbols: `1/5` at 11, `0` at 37 (forced), **`0` at 389 exactly** (the genuine zero,
  as a rational number).
- **E5** `[source]`, then `[script]`. Eta quotients spanning spaces of cusp forms (Rouse and Webb,
  arXiv:1311.1460, `[source, P]`): which `S₂(Γ₀(N))` on the ladder are spanned by eta quotients. **The sources answer
  it**: no prime level has `M₂` spanned by eta quotients; `η(z)²η(pz)²` exists for `p ≡ 11 (mod 12)` (11 and 23); at
  37 and 5077 (`≡ 1 mod 12`) eta quotients exist only in weights divisible by 12, and at 389 only in weights divisible
  by 4 (`[hand]` from their Lemma 12). So on the ladder only `S₂(Γ₀(11))` is spanned, and at the rungs of rank `≥ 1`
  the newform is not an eta quotient at all. The script of stage 14 asserts this by enumeration. The eta products of
  `M₂₄` cycle shapes (Dummit–Kisilevsky–McKay; Mason; `[source, S]`) are the bridge to S50.

### R. The BSD ladder (points)

- **R0** `[script]`. The probe, made exact where possible and convergent elsewhere: canonical heights by Silverman's
  algorithm (1988; `[source, S]` through Cremona §3.4, whose normalisation `ĥ = lim 4^{−n}·h(2ⁿP)`,
  `h = log max{|a|, c²}`, is the one for BSD and twice Silverman's, `[source, P]`) or by local heights, to 25 digits; the root numbers checked by the functional equation;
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
- **R5** `[script]`, construction sheet CS-R2. Rank two by special cycles. Graded, with no claim beyond the
  sources (`docs/S51-SOURCES.md` §§2, 4).
  - The trace `P_K` of the Heegner points of 389a1 is torsion for every `K`: `L(E/K, s) = L(E, s)·L(E_D, s)`
    vanishes to order `≥ 2` at 1, so `L′(E/K, 1) = 0`, and Gross–Zagier (Ch. V Thm 2.1, `[source, P]`) gives height
    0 (`[hand]` from the theorem); checked numerically.
  - What a pair of points would need (CS3 of S48: a zero-cycle on `E × E`).
  - The modified diagonal cycle of Gross–Schoen and the conjecture of Gross–Kudla (1992, Conj. 13.2, `[source, P]`):
    `N` squarefree, three newforms of the same level, and in general on the cube of a **Shimura curve** (it is
    `X₀(N)³` only when every local sign is `+1`). For one form `f = g = h` of prime level the sign of the triple
    product is `a_N(f)`, the root number of `f` (`[hand]`): the cycle case is the rungs of odd rank (37, 5077), on
    `X₀(N)³`, not 389; and there `L(f ⊗ f ⊗ f, s) = L(Sym³f, s)·L(f, s − 1)²` already vanishes to order `≥ 2`, so the
    conjectured height is 0. To be worked out in CS-R2.
  - Status of the conjecture: Yuan–Zhang–Zhang (preprint, 2012 and 2023 versions, unpublished; `[source, P]`) prove
    a totally real generalisation in the everywhere unramified case, and in general up to algebraic multiples of
    `log p` at the ramified primes. A newform of level `N` over `ℚ` is ramified at `N`.
  - Yun and Zhang (2017, `[source, P]`): over function fields of characteristic `> 2`, for everywhere unramified
    `π` and an étale double cover, every even derivative `𝓛^{(r)}(π, 1/2)` is a self-intersection of a
    Heegner–Drinfeld cycle on shtukas with `r` legs.
  - Rank 2 over `ℚ` by `p`-adic classes: Darmon–Rotger's generalised Kato classes (conjectural link to points);
    Darmon's points over real quadratic fields (conjectural; global over genus fields by Bertolini–Darmon 2009) and
    S48 8(c)'s geodesic periods.

### T. The Tate and Hodge ladder (cycles)

- **T0** `[script]`. Poles count cycles. For pairs on the ladder (11a1 × 37a1, 11a1 × 11a1, 11a1 × 11a3 (5-isogenous),
  `E_i × E_i`), the mean of `a_p(E)a_p(E′)/p` over primes is the pole order of `L(E ⊗ E′, s)` at `s = 2` (the
  pole and its residue `⟨f, g⟩`: Rankin, `[source, S]`; the prime number theorem for Rankin–Selberg: Liu–Ye 2007,
  `[source, S]`; the value is 1 exactly when the curves are isogenous over `ℚ`; the value 2 over the split primes
  in the CM case is `[hand]`): 0, 1, 1, and 2 over the primes split in `ℚ(i)`. And
  `ρ` by Frobenius at two primes (S48 stage 10's method) against explicit divisors.
- **T1** `[Lean]`. `ρ(E × E′) = 2 + rank Hom(E, E′)` on complex tori: the Hodge classes of `H²(E × E′)` are the two
  diagonal classes and the graphs of the maps of lattices that intertwine the complex structures (the split; S47
  `endoGraph`). The ladder `ρ = 2, 3, 4` as Gram determinants; the graph of a 5-isogeny (the fives again). The top
  rung is in hand over `ℤ`: S43's `integralHodgeConjectureFor_EiEi` (the four curves span the Hodge classes of
  `E_i × E_i` over `ℤ`). T1 generalises it to `E × E′` and ties `θ = [E × 0] + [0 × E]` to S48's primitive `θ^c/c!`.
- **T2** `[script]` exact, `[Lean]` for small `n`. Codimension 2: `dim Hdg⁴(Eⁿ) = n²(n² − 1)/12` for `E` without CM
  (Tate's count `C(n, 2)² − C(n, 1)·C(n, 3)`, `[source, S]` through Milne), and products of divisors span it; for
  `E_i` the count is `C(n, 2)²` (`[hand]`: the invariants of the CM torus), larger, and still spanned (Murasaki 1969
  for `Eⁿ`, Murty 1990 for every product of elliptic curves, `[source, S]` through Gordon's survey
  arXiv:alg-geom/9709030, `[source, P]`). The poles of `L(H⁴(Eⁿ), s)` at `s = 3` by Frobenius.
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
- **D3. Sources.** Read and graded in `docs/S51-SOURCES.md`: Carlson 1980 (through Carlson–Hain); Esnault–Viehweg
  (for the sequence; Bloch not checked); Mazur 1977 (Eisenstein ideal); Ogg 1973, 1975; Tate 1965, 1966; Faltings
  1983; Rankin (through later sources); Liu–Ye 2007; Buhler–Gross–Zagier 1985 (5077a1); Gross–Zagier 1986; Kolyvagin
  1988–90 (through Gross 1991); Silverman 1988 (through Cremona); Cremona 1997 (algorithms; heights; the series for
  `L^{(r)}`); Schaefer–Stoll 2004 (local images); Gross–Kudla 1992; Gross–Schoen 1995; Yuan–Zhang–Zhang (preprint);
  Yun–Zhang 2017; Darmon 2001, Bertolini–Darmon 2009, Darmon–Rotger; Rouse–Webb; Ligozat 1975, Newman,
  Gordon–Hughes; Murasaki 1969, Imai 1976, Murty 1990, Gordon's survey; TauCeti's `X3SubXAddOne/Rank.lean`. Every
  `[memory]` above was regraded in stage 0(b) (`docs/S51-SOURCES.md` §5).
- **D4. Cold review.** Before the package: fresh reviewers, given the Lean statements and the package text but not
  this plan's conclusions, look for inputs that contain their conclusions, false inputs, statements weaker than their
  names, and overclaims. Findings fixed and listed.

## 5. The walls (what stays open, stated plainly)

- BSD is not known for any curve of rank `≥ 2`; no construction of two independent rational points from
  special points or cycles is known in rank 2 over `ℚ`: Heegner points are torsion there, and the rank-2 analogues
  (generalised Kato classes, Darmon–Rotger) are `p`-adic Selmer classes whose link to points is conjectural
  (`[source, P]` for the pieces). No curve over `ℚ` of rank `≥ 2` is known to have finite `Ш`. At rank `≤ 1` the
  theorem "analytic rank = rank, `Ш` finite" needs Kolyvagin, Gross–Zagier and an auxiliary quadratic field
  (Waldspurger; Bump–Friedberg–Hoffstein; Murty–Murty) together. For 5077a1, Gross–Zagier rules out order 1; that
  the order is exactly 3 rests on the numerical non-vanishing of the third derivative (Buhler–Gross–Zagier). The leading term at rank `≥ 1` involves the regulator,
  which no finite computation gives exactly.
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
- **CS-E.** The eta multiplier at prime level: what Mathlib has for `η(γz)`, Dedekind sums, the criterion of Newman and
  Gordon–Hughes. (Stage 0(a): TauCeti has all three; the sheet is largely closed.)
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
