# BSD in rank two and higher: classical status, corpus status, PARI data, and targets

Prepared 16 December 2026 (read-only investigation; no repository was edited, nothing was built).
Scripts and their outputs: `scripts/numerics/rank2/`.

Tags used throughout:

- **[V-PARI]**: computed here with PARI (cypari2), exact unless a number is printed with decimals;
  decimals are for looking, never asserted.
- **[V-corpus]**: read by me in the Lean files or docs named, at the paths given.
- **[corpus-source]**: summarised in a corpus doc from a source that a reader agent fetched
  (the doc's own grading is quoted); not re-read by me.
- **[recalled]**: from memory; references given but not re-checked in this session.

Corpus paths are relative to the workshop root (branch `deep/2026-12-14-part2`, head `e13d759`) unless stated.
The Gross-formula work was then on branch `deep/gross-prime` (head `0e8a617`); it is merged since (STRUCTURES 1.315).

**Update (16 Dec 2026).** Target A1 is done: `TauTrack.RankTwoTwist.weakBSD_ETQ`, weak BSD for `19a1 ⊗ χ₋₂₃` with no hypotheses (STRUCTURES 1.317).

---

## 0. The point of departure: rank two is already open in the corpus

The brief assumed that weak BSD for 389a1 still needs an argument for `L(E, 1) = 0`. It does not:
the corpus already proves weak BSD for 389a1 with no hypotheses.

| Statement | Lean name | File | Status |
|---|---|---|---|
| `rank 389a1(ℚ) = 2`, `E(ℚ) ≅ ℤ²`, `#Sel₂ = 4` | `finrank_point_curve389a1`, `nonempty_addEquiv_point_curve389a1`, `card_selmerGroup₂_curve389Model_eq_four` | `tau-track/TauTrack/S51/Rank389Exact.lean` | [V-corpus] |
| `L(f, 1) = 0` for a level-389 newform with `a₂ = −2` (modular symbols: `T₂` eigenvalue and `cuspIntegral_eq_zero_level389`) | `TauTrack.S52.L_one_eq_zero_of_coeff_two` | `S52/Analytic389.lean` | [V-corpus] |
| order `≥ 2` (even, from `a₃₈₉ = 1` via TauCeti's Atkin–Lehner parity, and not 0) | `two_le_analyticRank` | `S52/Analytic389.lean` | [V-corpus] |
| `L″(f, 1) = 2x·Σ aₙK(nx)`, `Σ ≥ 0.44` (terms `n ≤ 20`, tail by `|aₙ| ≤ n²`) | `Modularity389.deriv_deriv_L_eq`, `series389_ge` | `BSDLadder/Rank389Clause.lean`, `Rank389Mellin.lean` | [V-corpus] |
| modularity of 389a1 (theta series of 14 quaternary lattices; Kronecker certificate to `q⁶⁵⁰`) | `coeffs389`, `traces389`, `coeff_eq_LFunction_389a1` | `BSDLadder/Coeffs389/Proof.lean` | [V-corpus] |
| **every continuation of `L(389a1, s)` vanishes to order exactly 2 = rank** | `analyticOrderNatAt_eq_two_389a1`, `analyticOrderNatAt_eq_finrank_389a1` | `BSDLadder/Coeffs389/Proof.lean` | [V-corpus] |
| **`FormalConjectures.WeakBSD` for 389a1** | `TauTrack.BSDBridge.weakBSD_389a1` | `BSDBridge/WeakBSDCurves.lean:93` | [V-corpus]; `#print axioms` = `[propext, Classical.choice, Quot.sound]` in an earlier session's record |
| `Ш(389a1)[2] = 0` (short and Cremona models) | `sha_torsionBy_two_curve389Model`, `sha_torsionBy_two_curve389a1` | `S51/ShaTwo.lean`, `BSDLadder/ShaTwoCremona.lean` | [V-corpus], names from `docs/S51-PACKAGE.md`, `docs/S77-LADDERS.md` |
| Gram determinant of `(0,0), (−1,1)` equals `[E(ℚ):⟨P₁,P₂⟩]²·Reg`; saturation **not** proved | `gram_points389_eq_index_sq_mul_regulator` | `RankLattice/Lattice389.lean` | [V-corpus] |
| `rank 5077a1(ℚ) = 3`, `E(ℚ) ≅ ℤ³`, `Ш[2] = 0` | `finrank_point_curve5077a1`, `nonempty_addEquiv_point_curve5077a1`, `sha_torsionBy_two_curve5077Model` | `S51/Rank5077Exact.lean`, `S51/ShaTwo.lean` | [V-corpus] (names from `docs/S51-PACKAGE.md` table) |
| 5077a1 analytic side | none | listing: `grep -rln "curve5077\|5077a" tau-track/TauTrack` returns only `S51/{ShaTwo,Rank5077,Cubic20308,Rank5077Exact}.lean`, `BSDLadder/ShaTwoCremona.lean`, `Szpiro/Ratios.lean` (16 Dec) | [V-corpus] |
| `L(f₁₉ ⊗ χ₋₂₃, 1) = 0` exactly, from Gross's formula and `L(f₁₉, 1) ≠ 0` (and seven other pairs) | `TauTrack.GrossPrime.Q19.twist_central_value_eq_zero_19_m23` | `GrossPrime/Q19GrossPrimeD.lean:640` (branch `deep/gross-prime`) | [V-corpus]; axioms record `[propext, Classical.choice, Quot.sound]` (rechecked at merge, STRUCTURES 1.315) |

So the frontier is: (a) a second rank-two weak BSD by a mechanism that generalises (Gross's
formula on the twist family), (b) rank three (5077a1), (c) strong-BSD-shaped statements in rank two.

---

## 1. Classical status (question 1)

### 1.1 How the analytic rank is determined exactly in rank r ≤ 3 [recalled]

Let `E/ℚ` be modular of conductor `N` with root number `w = (−1)^{ord}`.

1. **Parity.** `w` is computable (`w = −a_N` at prime `N` for weight 2; in general Atkin–Lehner
   eigenvalues). It forces `L^{(k)}(E, 1) = 0` for all `k` of the wrong parity.
2. **Low derivatives that the sign does not force.** If `rank E(ℚ) ≥ 2` is known (points), then
   `ord_{s=1} L(E, s) ≥ 2` by the **contrapositive of Gross–Zagier–Kolyvagin**: `ord ≤ 1` implies
   `rank = ord` (Gross–Zagier, Invent. Math. 84 (1986); Kolyvagin, Izv. Akad. Nauk SSSR 52 (1988) and
   "Euler systems", Grothendieck Festschrift II (1990); the auxiliary imaginary quadratic field from
   Bump–Friedberg–Hoffstein, Invent. Math. 102 (1990) or Murty–Murty, Ann. of Math. 133 (1991), or
   Waldspurger). For `k = 0` alone there are two further routes: Kato's Euler system
   (`L(E,1) ≠ 0 ⇒ rank 0`; Kato, Astérisque 295 (2004)), and the exact rational number
   `L(E, 1)/Ω` from modular symbols (Manin–Drinfeld; Cremona, *Algorithms for modular elliptic
   curves*, 2nd ed. 1997, §2.8, §2.11), which gives `L(E, 1) = 0` as an identity in `ℚ`.
3. **The first non-vanishing derivative.** `L^{(r)}(E, 1) ≠ 0` from a rigorous numerical lower bound
   of the rapidly convergent series `L^{(r)}(E, 1) = 2x·Σ aₙ K_r(nx)` (`x = 2π/√N`,
   `K_r(y) = ∫₁^∞ log^r t e^{−yt} dt`), with an explicit tail (Buhler–Gross–Zagier, Math. Comp. 44
   (1985) 473–481; Cremona, §2.13).

This determines `ord` exactly when `ord ≤ 3`: for `ord = 2` (sign `+1`), step 2 kills `L(E,1)`,
parity kills `L′`; for `ord = 3` (sign `−1`), parity kills `L` and `L″`, and step 2 (rank ≥ 2 plus
GZK) kills `L′`.

### 1.2 389a1 (`y² + y = x³ + x² − 2x`, rank 2)

- Proved classically [recalled]: `E(ℚ) = ℤ(0,0) ⊕ ℤ(1,0)` (2-descent: Cremona's tables / mwrank;
  generators saturated), `ord_{s=1} L = 2` (modular symbols give `L(E,1)/Ω = 0`, sign `+1` kills `L′`,
  `L″(E,1)/2 = 0.7593…` bounded below rigorously). **Weak BSD for 389a1 is a theorem**, curve by curve,
  from these three inputs plus modularity. [V-corpus] the same chain is now a Lean theorem (§0).
- `Ш(389a1)[2] = 0` by 2-descent [V-PARI: `ellrank` returns `[2, 2, 0, …]` and `#ell2cover = 2`, so
  `dim Sel₂ = 2 = rank`; V-corpus: Lean].
- `Ш(389a1)[p] = 0` for many odd `p`: **[corpus-source]** `docs/S51-SOURCES.md` §9, from the author
  preprint of W. Stein and C. Wuthrich, "Algorithms for the arithmetic of elliptic curves using
  Iwasawa theory", Math. Comp. 82 (2013): "Thm 12.3: for the rank-2 curve of conductor 389,
  `Ш[p] = 0` for every good ordinary `p < 48 859` except `p = 16 231`". Method: Kato's divisibility
  (`char X | L_p`), Schneider/Perrin-Riou (`ord_T char X ≥ r`, equality iff the `p`-adic height is
  non-degenerate and `Ш[p^∞]` finite), and the leading coefficient of the Mazur–Tate–Teitelbaum
  `p`-adic `L`-function (Invent. Math. 84 (1986)) computed from modular symbols.
- **Not known** [recalled; corroborated by the corpus summary of R. L. Miller, LMS J. Comput. Math. 14
  (2011), in `docs/S51-SOURCES.md` §2]: finiteness of `Ш(389a1)`, and the leading-coefficient
  identity `L″(E,1)/2 = Ω·Reg·#Ш·∏c_p/#tors²` (even granting `Ш` finite: no formula relates `L″(E,1)`
  to heights for any curve over ℚ). Numerically the identity holds with `#Ш_an = 1` [V-PARI, §4].

### 1.3 5077a1 (`y² + y = x³ − 7x + 6`, rank 3)

- [recalled] J. Buhler, B. Gross and D. Zagier, "On the conjecture of Birch and Swinnerton-Dyer for an
  elliptic curve of rank 3", Math. Comp. 44 (1985) 473–481: `ord_{s=1} L(E, s) = 3`. The sign is `−1`;
  `L′(E,1) = 0` came from the Gross–Zagier formula (then announced) by showing that the relevant
  Heegner point is torsion; `L‴(E,1)/6 = 1.7318…` was bounded below rigorously. With the rank 3
  (three independent points and a 2-descent), **weak BSD for 5077a1 is a theorem**. Today the cleaner
  argument for `L′ = 0` is the GZK contrapositive of §1.1.
- `Ш[2] = 0` [V-PARI: `ellrank` `[3, 3, 0, …]`, `#ell2cover = 3`; V-corpus: Lean, short model].
  [corpus-source] Stein–Wuthrich Thm 1.1: `Ш[p] = 0` for curves of rank `≥ 2`, conductor `≤ 30 000`,
  non-CM, good ordinary `5 ≤ p < 1000` with `ρ̄_p` surjective (this covers 5077a1 at such `p`, as
  the corpus reader states the theorem).
- Not known: finiteness of `Ш(5077a1)`; the leading-coefficient identity.

### 1.4 Why weak BSD is out of reach in analytic rank ≥ 4 [recalled]

The algebraic rank of a given curve is computable (descent plus points), and parity, GZK and the
numerical lower bound all still work. What fails is step 2 of §1.1 beyond the first two derivatives:
no method proves `L″(E, 1) = 0` (needed for rank 4, sign `+1`) or `L‴(E, 1) = 0` (rank 5, sign `−1`).
GZK only reaches `ord ≤ 1`, modular symbols only `L(E,1)` (and twists), and there is no Gross–Zagier
formula for higher derivatives over number fields (over function fields there is: Z. Yun and W. Zhang,
"Shtukas and the Taylor expansion of L-functions", Ann. of Math. 186 (2017)). So for a rank-4 curve
one gets `ord ∈ {2, 4}` and cannot decide. To my knowledge no elliptic curve over `ℚ` is known to have
analytic rank `≥ 4` (W. Stein has listed this as an open problem). Over `𝔽_q(t)` BSD is known for many
curves of arbitrarily large rank (Tate 1966, Milne 1975; D. Ulmer, Ann. of Math. 155 (2002)), and
[V-corpus] the corpus reproduced the function-field formula at ranks 0, 2, 4 by script
(`docs/S51-PACKAGE.md` §3, item (D)).

### 1.5 Strong BSD in rank ≥ 2: partial results [recalled unless tagged]

- **Finiteness of `Ш` is unknown for every curve of rank `≥ 2`** (and the analytic order of `Ш` is not
  known to be rational for any such curve; [corpus-source] Miller 2011 as summarised in
  `docs/S51-SOURCES.md` §2).
- **Descent** proves `Ш[2] = 0`, and with more work `Ш[4]`, `Ш[3]` (3-descent: Schaefer–Stoll;
  Cremona–Fisher–O'Neil–Simon–Stoll) for specific curves.
- **Kato + `p`-adic methods** (Kato 2004; Mazur–Tate–Teitelbaum 1986; Schneider 1985;
  Perrin-Riou): if `ord_T L_p(E, T) = rank E(ℚ)` at a good ordinary `p` with the hypotheses of Kato's
  theorem, then `corank Sel_{p^∞}(E/ℚ) = rank`, so `Ш[p^∞]` is finite; a `p`-adic unit leading term
  gives `Ш[p] = 0`. This is Stein–Wuthrich 2013 ([corpus-source] as above). [V-corpus script]
  `docs/S51-PACKAGE.md` §3 (C): the `p`-adic `L`-function of 389a1 has order 2 at `p = 3, 5, 7, 11, 13`.
- **Skinner–Urban** (Invent. Math. 195 (2014)): the Iwasawa main conjecture for `GL₂` (under
  hypotheses), giving equality `char X = (L_p)`; in rank `≥ 2` this turns the `p`-adic BSD leading
  term into `#Ш[p^∞]` when the `p`-adic regulator is non-zero, but says nothing about the complex
  leading coefficient.
- **Kolyvagin's structure theorem** (Kolyvagin, "On the structure of Selmer groups", Math. Ann. 291
  (1991)): if some Kolyvagin class is non-zero, the `ℤ_p`-coranks of the eigenspaces of
  `Sel_{p^∞}(E/K)` are determined by the least number `ν` of Kolyvagin primes carrying a non-zero
  class (one eigenspace has corank `ν + 1`, the other at most `ν`). With `ν = 1` and rank 2 this
  gives `Ш(E/ℚ)[p^∞]` finite. **Kolyvagin's conjecture** (some class non-zero) was proved under
  hypotheses by W. Zhang, "Selmer groups and the indivisibility of Heegner points", Camb. J. Math. 2
  (2014). D. Jetchev, K. Lauter and W. Stein, J. Number Theory 129 (2009), computed Kolyvagin classes
  for rank-two curves: the corpus records "Kolyvagin's conjecture verified for 389a1 with
  `K = ℚ(√−7)`, `ℓ = 5`, `p = 3`" (`docs/S51-SOURCES.md` §10, graded `[memory]` there); my own
  recollection is that the paper presents this as evidence from approximated Heegner points, so
  whether it is a proof should be re-read before use. [V-corpus script] `κ₅ ≠ 0` at 389a1
  (`docs/S51-PACKAGE.md` §3 (E)).
- **`p`-converse theorems** (Skinner, Ann. of Math. 191 (2020); W. Zhang 2014; Burungale–Tian for rank
  zero; Burungale–Castella–Skinner) go from Selmer corank `≤ 1` to analytic rank `≤ 1`; nothing in
  rank `≥ 2`.
- **Bhargava–Skinner–Zhang** (arXiv:1407.1826): a positive proportion (at least 66.48%) of curves
  ordered by height satisfy the rank part of BSD and have finite `Ш`; all of these are of rank
  `≤ 1`.
- **General theorem available in rank ≥ 2**: `rank E(ℚ) ≥ 2 ⇒ ord ≥ 2` (GZK contrapositive) for every
  `E/ℚ`; and `rank ≥ 2`, `w = −1` `⇒ ord ≥ 3`. No theorem goes from `ord = 2` to `rank ≥ 1`: no
  construction of points (or of a cycle whose height is `L″(E,1)`) is known in rank two over `ℚ`
  (corpus wall statement, `docs/S51-PACKAGE.md` §3; conjectural or `p`-adic approaches include
  Darmon's Stark–Heegner points and Darmon–Rotger's diagonal cycles).

---

## 2. The twist route in our corpus (question 2)

### 2.1 The eight Gross-zero twists [V-PARI, `rank2/rank2_data.py`, output `rank2_data.out`]

For each pair, `E^D` is the minimal model of `elltwist(E, D)`; all have trivial torsion, root number
`+1`, additive type `I₀*` at `q = |D|` with `c_q = 4`, `ellrank = [2, 2, 0, …]` (so rank 2 and
`dim Sel₂ = 2`, `Ш[2] = 0`), and `#Ш_an = (L″(1)/2)/(ellbsd·Reg) = 1.000…` (38 digits). PARI's
`ellanalyticrank` returns `L^{(r)}(1)` itself, not `/r!`.

| `(N, D)` | minimal model `[a₁,a₂,a₃,a₄,a₆]` | conductor | generators (saturated, index < 100) | `L″(1)/2` | `Reg` (PARI `ellheight`) |
|---|---|---|---|---|---|
| (19, −23) | `[0,1,1,−4937,140415]` | 10051 = 19·23² | (15, 264), (61, 264) | 3.25094759870863 | 0.944429848833442 |
| (11, −47) | `[0,−1,1,−22826,2411880]` | 24299 = 11·47² | (63, 1104), (110, 1104) | 2.89881450254343 | 1.70285890883407 |
| (11, −103) | `[0,1,1,−109626,25268182]` | 116699 | (343, 5304), (3742, 228093) | 6.23989225174495 | 5.42631516407800 |
| (19, −83) | `[0,1,1,−64297,6654710]` | 130891 | (−194, 3444), (469/4, 6885/8) | 5.84443350220868 | 3.22535323757575 |
| (109, −59) | `[1,−1,1,−28501,1861954]` | 379429 | (−44, 1762), (1726, 70497) | 11.4914534689535 | 3.71321035381315 |
| (67, −83) | `[0,1,1,−84964,9506756]` | 461563 | (304, 3444), (−28, −3445) | 3.00821711729695 | 1.13062904491088 |
| (109, −67) | `[1,−1,1,−36754,2725454]` | 489301 | (218, 2135), (1024/9, 695/27) | 4.99633236399570 | 1.72043118484103 |
| (67, −131) | `[0,1,1,−211652,37418448]` | 1149787 | (−306, 8580), (741/4, 17157/8) | 5.87791035789609 | 2.77543154398566 |

The smallest conductor is **(19, −23)**, which is also the one where the analytic certificate is
one-sided (§2.4). It is the recommended twist.

### 2.2 The curve `E₁₉,₋₂₃ = 19a1 ⊗ χ₋₂₃` [V-PARI, `rank2/twist19_detail.py`, `twist19_detail.out`; `rank2/parity_functionals.py`]

- Model `y² + y = x³ + x² − 4937x + 140415`, `Δ = −19³·23⁶`, `j = −89915392/6859` (that of 19a1),
  conductor `10051`, `I₃` at 19 (non-split: `a₁₉ = −1`, `c₁₉ = 1`), `I₀*` at 23 (`c₂₃ = 4`), good at 2.
  The isogeny class has three curves (matrix `[1,3,3;3,1,9;3,9,1]`); the twist of 19a3 is the smaller
  model `y² + y = x³ + x² + 353x + 230` (`Δ = −19·23⁶`, generators (38, 264), (84, 793)).
- **Coefficients**: `aₙ(E^D) = (−23/n)·aₙ(19a1)` for all `n ≤ 5000` (exact); `a₁₉ = −1`,
  `a₂₃ = a₅₂₉ = 0`; `(−23/−19) = +1`, root number `+1`.
- **Points**: `P₁ = (15, 264)`, `P₂ = (61, 264)` on the curve, `P₁ + P₂ = (−77, −265)`.
- **Torsion**: `#E(𝔽₂) = 3`, `#E(𝔽₇) = 7`, so `E(ℚ)_tors = 0`.
- **Mod-2 independence** (brute force over `𝔽_p`): `#E(𝔽₃) = 6` with `(P₁, P₂ ∉ 2E(𝔽₃)) = (0, 1)`;
  `#E(𝔽₁₃) = 18` with `(1, 1)`. Both 2-Sylow subgroups are cyclic, so these are homomorphisms to
  `ℤ/2`, independent on `⟨P₁, P₂⟩`: the corpus's "parity functionals" argument for 389a1 applies
  with `p = 3, 13`.
- **2-descent data**: the 2-division cubic `4x³ + 4x² − 19748x + 561661` defines the cubic field
  `x³ − 2x − 2` of discriminant `−76` (the field of `GenusOneBSD/Cubic76.lean`, which proves class
  number 1 and unit rank 1 in Lean); fundamental unit `x² − x − 1`; `2 = 𝔭³`, `19 = 𝔭²𝔮`,
  `23 = 𝔭𝔭′𝔭″` (three primes of degree 1). `ellrank = [2, 2, 0]`, `#ell2cover = 2`: `Sel₂ ≅ (ℤ/2)²`.
- **BSD numbers**: `L″(1)/2 = 3.25094759870863`, `Reg = 0.944429848833442`, `Ω·∏c_p = ellbsd =
  3.44223300727333` (`Ω = 0.860558…`, `∏c_p = 4`), `#Ш_an = 1.000…`. Modular degree 12672.

### 2.3 What weak BSD for `E₁₉,₋₂₃` takes, item by item

| Item | What exists | What is new |
|---|---|---|
| `L(f₁₉ ⊗ χ₋₂₃, 1) = 0` exactly | `GrossPrime.Q19.twist_central_value_eq_zero_19_m23` (branch `deep/gross-prime`): Gross's formula at level 19 for `D = −23` gives `Σψᵢeᵢ(−23) = 0` (`e = (4, 4)`), and `L(f₁₉,1) ≠ 0` from `D = −7` | merge the branch |
| modularity of 19a1 | `BSDLadder/Curve19a1.lean`: `newform19`, `cusp19`, `traces19`, `modularity19`, `frickeSign_newform19 = −1`; no named inputs (docstring) | — |
| the twisted form and its continuation | TauCeti `CuspForm.twist`, `CuspForm.qExpansion_twist_coeff` (listed in the docstring of `TauCeti/NumberTheory/ModularForms/Twist/Basic.lean`); corpus `qExpansion_twistChiD_coeff` (`GrossZagier/RankinSelbergOne.lean`); corpus `GrossZagier/RankinSelbergOne.lean:4028` `twistChiD`, `CentralValue32/TwistFrickeLevel.lean` `FrickeLevel.twistForm`; entire extension from TauCeti's `hasEntireExtension_qExpansion_coeff` (`NumberTheory/ModularForms/LFunction/Basic.lean`); the χ₋₈ pattern `TwistFamily/TwistLFunction.lean:224` `exists_isContinuationOn_univ_of_twist`, `:235` `continuation_eq_L_of_twist` (used for M19 in `TwistFamily/LFunction19.lean`) | `twistChiD 19 fund_m23 cusp19 = FrickeLevel.twistForm cusp19 χ₋₂₃` (both are `CuspForm.twist` of the restriction) |
| `aₙ(E^D) = χ₋₂₃(n)aₙ(19a1)` for all `n` | `TwistFamily/TwistLFunction.lean:109` `LFunction_eq_chi8_mul_of_traces` (χ₋₈ only); TauCeti `frobeniusTrace_quadraticTwistOf` (any odd `p`); the additive criterion `LFunction_baseChange_prime_pow_succ_of_additive` (`v₂₃(Δ) = 6 < 12`, `23 ∣ c₄`) | generalise to `χ_D`, `D = −q`; `p = 2` (good for both, `χ₋₂₃(2) = 1`) and `p = 19` by point counts (`decide`) |
| sign `+1` | `FrickeLevel.normalizedFricke_twistForm`, `twistForm_functional_equation` (Birch's lemma at level `N`, any primitive quadratic `ψ` mod `r` prime to `N`): `W_{Nr²}(f⊗ψ) = (c₀ψ(−N)/N)(f⊗ψ)`. `S69/TwistFE.lean` is about weight-one Eisenstein series, not this sign | instance `c₀ = −19`, `χ₋₂₃(−19) = 1`: `F ∣ W₁₀₀₅₁ = −F`, `Λ(2 − s) = Λ(s)` |
| `L′(F, 1) = 0` | follows from `Λ(2 − s) = Λ(s)` and `L(F,1) = 0`; `BSDLadder/Rank389Factor.lean` has the general `hasDerivAt_L_one_of_eq_zero`, `deriv_deriv_L_one_of_eq_zero` (any arithmetic `Γ`) | short |
| `L″(F, 1) ≠ 0` | 389-specific: `Rank389Mellin.lean` (`Λ″(1) = 2Σ aₙK(nx)` for `Newform 389 2`), `Rank389Integrals.lean` (`K`, chord and tangent bounds, `K(y) ≤ 2e^{−y}/y³`, general in `y`); the first-derivative analogue is already general: `TwistFamily/DerivSeries.lean` (`series_pos_of_certificate`, `deriv_L_ne_zero_of_certificate`, any `F ∈ S₂(Γ)` with `F(−1/(Nz)) = Nz²F(z)`) | generalise `Rank389Mellin` to any `F` with `F(−1/(Nz)) = −Nz²F(z)` (as `DerivSeries` generalised `Rank37Derivative`), plus a certificate at `N′ = 10051` (§2.4) |
| `analyticOrderAt = 2` | `Rank389Factor.analyticOrderAt_eq_two_of_deriv_deriv_ne_zero` | — |
| `rank E^D(ℚ) ≥ 2`, torsion 0 | template `S51/Rank389.lean` (`two_le_finrank_point_curve389a1` by parity functionals, `torsion_curve389a1_eq_bot`) | points and `p = 3, 13` (§2.2) |
| `rank ≤ 2`: `#Sel₂ ≤ 4` | `S51/ShaTwo.lean:153` `card_selmerGroup₂_eq` (`#Sel₂ = 2^r·#E[2]·#Ш[2]`, TauCeti's `Ш`); `GenusOneBSD/Cubic76.lean` (the same field, class number 1); `TwistFamily/ShaTwo19.lean` (the twist of 19a1 by −8: primes above 19, `ev` at `𝔮`, `additive_eq_of_two_primes`, `ParityAtTwo`) | the largest new piece: `S = {2, 19, 23}`, three primes above 23, the local image at 23 (`I₀*`, full 2-torsion over `ℚ₂₃`), non-split `I₃` at 19 (ShaTwo19 had split `I₃`), possibly `ℝ` |
| `WeakBSD` | `BSDBridge/LSeriesBridge.lean:422` `weakBSD_of_analyticOrderAt_eq_finrank` | assembly |

**No named input is needed.** Every analytic and arithmetic input is either in the corpus, on the
Gross branch, or a generalisation of an existing file.

### 2.4 Size of the analytic certificates [V-PARI/mpmath, `rank2/lseries_size.py`, `lseries_size.out`; floats, for sizing only]

`L^{(r)}(1) = 2x·S`, `S = Σ aₙK_r(nx)`. "One-sided" means: lower bound for the first term, upper
bounds only for the negative terms `n ≤ M`, tail by `|aₙ| ≤ n²` and `K_r(y) ≤ r!e^{−y}/y^{r+1}`
(the scheme of `DerivSeries.series_pos_of_certificate`).

| Curve | `N` | `r` | `x` | `S` | first term `K_r(x)` | Σ negative terms | `M` (tail `< S/10`, `|aₙ| ≤ n²`) | `M` with `|aₙ| ≤ d(n)√n` | non-zero `aₙ`, `n ≤ M` |
|---|---|---|---|---|---|---|---|---|---|
| 389a1 | 389 | 2 | 0.31857 | 2.38351 | 4.2476 | −2.1181 | 12 | 7 | 11 |
| 5077a1 | 5077 | 3 | 0.08818 | 58.919 | 154.23 | −125.72 | 47 | 22 | 42 |
| 19a1⊗χ₋₂₃ | 10051 | 2 | 0.06267 | 51.872 | 100.97 | −57.816 | 88 | 35 | 57 |
| 11a1⊗χ₋₄₇ | 24299 | 2 | 0.04031 | 71.918 | 210.95 | −208.38 | 158 | 60 | 132 |

At (19, −23) the one-sided certificate has a margin of about 38 (101 − 58 − tail ≈ 5). At (11, −47)
it fails (211 − 208 leaves less than the tail), so that pair needs two-sided enclosures of every
term. 5077a1 also works one-sided.

### 2.5 Comparison with 389a1

389a1's central zero came from a level-389 accident (`a₂ = −2` and a modular-symbol relation at
level 389, `S52/Analytic389.lean`). The twist's central zero comes from Gross's formula, which
the branch has at eight prime levels (11, 17, 19, 67, 73, 89, 109, 113) for prime discriminants
`D = −q` with `q ≤ 131` (branch log, commits `2978dba`, `85ad1c0`, `6f83eaf`, `0e8a617`; the eight
zero theorems `twist_central_value_eq_zero_{11_m47, 11_m103, 19_m23, 19_m83, 67_m83, 67_m131,
109_m59, 109_m67}` are in `GrossPrime/Q{11,19,67,109}GrossPrimeD.lean`), so the method produces
rank-two examples as a family wherever the quaternion sum `Σψᵢeᵢ(D)` vanishes. The twist also brings additive reduction and a composite
conductor into rank two, and gets modularity for free from the level-19 form, whereas 389a1 needed
the `q⁶⁵⁰` Kronecker certificate.

| | 389a1 | 19a1⊗χ₋₂₃ |
|---|---|---|
| conductor | 389 (prime, `I₁`) | 10051 = 19·23² (`I₃` non-split, `I₀*`) |
| `w` | +1 | +1 |
| `L(E,1) = 0` | modular symbols at 389 (Lean, S52) | Gross's formula at 19, `D = −23` (Lean, branch) |
| modularity | theta series, 14 lattices, `q⁶⁵⁰` (Lean) | twist of `f₁₉` (Lean pieces exist) |
| generators | (0, −1), (1, 0) | (15, 264), (61, 264) |
| `Sel₂` | `(ℤ/2)²`, `A(∅,2)` suffices | `(ℤ/2)²`, needs `S = {2,19,23}` |
| `L″(1)/2` | 0.759316500288427 | 3.25094759870863 |
| `Ω·∏c_p` | 4.98042512171011 (`c = 1`) | 3.44223300727333 (`c₂₃ = 4`) |
| `Reg` | 0.152460177943144 | 0.944429848833442 |
| `#Ш_an` | 1.000… | 1.000… |
| modular degree | 40 | 12672 |
| weak BSD in Lean | done (`weakBSD_389a1`) | target A1 |

---

## 3. Strong-BSD-shaped statements in rank ≥ 2 (question 3)

What exists in Lean and what each piece would need:

| Piece | Status | Needs |
|---|---|---|
| `#Sel₂ = 2^r`, `Ш[2] = 0` | done for 389a1, 5077a1 [V-corpus]; for `E₁₉,₋₂₃` in target A1 | — |
| `Ш[3] = 0` | not in corpus for 389a1 (no 3-isogeny: full 3-descent needs a degree-8 étale algebra); for `E₁₉,₋₂₃` a 3-isogeny exists (isogeny matrix above), so a 3-isogeny descent over `ℚ(√−23)` (class number 3) is conceivable | descent work; not costed here |
| `Ш[p] = 0`, general odd `p` | classical only via Kato/Stein–Wuthrich (§1.5) | Kato's divisibility, Mazur's control theorem, the MTT `p`-adic `L`-function (absent: listing in §6) |
| torsion, Tamagawa numbers | torsion done for 389a1, 5077a1; Tamagawa machinery in `BSDBridge/StrongBSDTamagawa.lean`, `LocalTamagawa/` (used for rank-0 strong BSD) | instances: `c₃₈₉ = 1`; `c₁₉ = 1`, `c₂₃ = 4` for the twist |
| canonical heights, regulator | TauCeti: `Point.canonicalHeight` (limit `h(2ⁿP)/4ⁿ`), parallelogram law, `neronTatePairing`, `regulator`, `regulator_eq_abs_det_neronTateGramMatrix` (`TauCeti/AlgebraicGeometry/EllipticCurve/CanonicalHeight/*.lean`, `MordellWeil/Regulator/*.lean`), but `abs_canonicalHeight_sub_naiveHeight_le` gives only `∃ D` (inexplicit). Corpus: explicit duplication bounds `DupBounds` and `h − log(nε)/3 ≤ ĥ ≤ h + log K/3` (`Index11/HeightBound.lean`), instances for two twists of 11a1 (`Index11/HeightBoundTwists.lean`); rank-two regulator as a Gram/Λ² value and `det Gram = index²·Reg` (`RankLattice/RegulatorRankTwo.lean`, `Lattice389.lean`) | for 389a1: a `DupBounds` instance, a lower bound for `ĥ` on non-torsion points (point search below `C`), `p`-saturation for the few `p` below the Hermite bound by reduction (Siksek), giving `[E(ℚ):⟨P₁,P₂⟩] = 1`; then interval enclosures of `ĥ(Pᵢ)`, `⟨P₁,P₂⟩` from `h(2ⁿP)/4ⁿ` |
| real period `Ω` | FormalConjectures `realPeriod` restated in `BSDBridge/Statements.lean`; period bounds technique in `Bridge37b/PeriodBounds.lean` | an enclosure for 389a1 |
| leading coefficient | lower bound `L″(1) ≥ 2x·0.44` for 389a1; no upper bound | two-sided certificate (12 terms suffice at 389) |
| the formula itself | **open classically** for every rank-2 curve, even modulo `Ш` | — |

With the enclosures, the reachable strong-BSD-shaped theorems for 389a1 are:

1. `StrongBSD(389a1) ↔ (Ш(389a1) = 0 ∧ L″(E,1)/2 = Ω·Reg)` (an unfolding of the definitions once
   torsion and `∏c_p = 1` are in place, like `birchSwinnertonDyer_E37Q_iff` at 37a1);
2. `StrongBSD(389a1) → Ш(389a1) = 0`: with `Ш[2] = 0` a finite `Ш` has odd order. With saturation
   (`Gram(P₁, P₂) = Reg`), an enclosure of `(L″/2)/(Ω·Gram)` inside `(0, 3)` forces `#Ш = 1`.
   Without saturation the same enclosure gives only `#Ш = [E(ℚ):⟨P₁,P₂⟩]²`, since
   `Gram = index²·Reg` (`gram_points389_eq_index_sq_mul_regulator`).

Neither touches the open part; both are honest "strong BSD reduces to exactly these two classical
unknowns" statements. The `p`-adic analogue (MTT's `p`-adic BSD at `p = 5, 7`, which the corpus
reproduced by script) has the same structure.

---

## 4. PARI commands and outputs

All runs: `systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 ~/Math/.venv/bin/python -I <script>`
in `scripts/numerics/rank2/`.

| Script | Commands | Output file |
|---|---|---|
| `rank2_data.py` | `ellinit`, `ellminimalmodel`, `ellglobalred`, `ellrootno`, `elltors`, `elllocalred`, `ellanalyticrank`, `ellrank`, `ell2cover`, `ellsaturation(·,·,100)`, `ellheightmatrix`, `ellbsd`, `elltwist` | `rank2_data.out` |
| `twist19_detail.py` | the isogeny class of the twist, `ellan` comparison with `kronecker(−23, n)` to `n = 5000`, `ellisoncurve`, `elladd`, `polredabs`/`nfdisc`/`bnfinit`/`idealprimedec` of the 2-division cubic, `ellisomat`, `elldivpol` | `twist19_detail.out` |
| `parity_functionals.py` | pure Python: `#E(𝔽_p)` and membership of `P₁, P₂` in `2E(𝔽_p)` by enumeration | `parity_functionals.out` |
| `lseries_size.py` | `ellan` and `mpmath.quad` for `K_r(nx)`; tail bounds | `lseries_size.out` |
| `moddeg.py` | `ellmoddegree`, `mfdim` | `moddeg.out` |
| `cubic11.py` | 2-division cubics of 11a1, 19a1, 67a1, 109a1; `polredabs`, `nfdisc` | `cubic11.out` |
| `ghsearch.sh` | paced `gh search code` queries (§6) | `ghsearch.out` |

Key outputs for the two classical curves (`rank2_data.out`):

```
389a1  [0,1,1,-2,0]  N = 389, disc 389, j = 1404928/389, root number 1, torsion 1, I1, c = 1
  ellanalyticrank [2, 1.51863300057685...]  -> L''(1)/2! = 0.759316500288426770
  ellrank 2 2 0 [[-2,0],[4,8]]; #ell2cover = 2; ellsaturation -> [[0,-1],[1,0]]
  Reg = 0.152460177943143751624; ellbsd = 4.98042512171011015064; Sha_an = 0.99999999999999999999
5077a1 [0,0,1,-7,6]  N = 5077, root number -1, torsion 1, I1, c = 1
  ellanalyticrank [3, 10.3910994007158...] -> L'''(1)/3! = 1.731849900119300689
  ellrank 3 3 0 [[-3,0],[-1,3],[11,35]]; #ell2cover = 3; ellsaturation -> [[1,-1],[2,-1],[0,-3]]
  Reg = 0.417143558758383969817; ellbsd = 4.15168798308693304988; Sha_an = 1.00000000000000000000
moddeg.out: 389a1 modular degree 40; 5077a1 modular degree 1984; 19a1 x chi_-23 modular degree 12672;
            dim S_2(Gamma_0(5077)) = 422; dim S_2(Gamma_0(389)) = 32
```

These agree with the corpus's own script values (`docs/S51-PACKAGE.md` §2: `Ω`, `R`, `L^{(r)}(1)/r!`
for 389a1 and 5077a1 to the digits shown there).

---

## 5. Ranked targets

### Provable in the corpus now (no named inputs)

**A1 (top). Weak BSD for `E₁₉,₋₂₃ = 19a1 ⊗ χ₋₂₃`** (`y² + y = x³ + x² − 4937x + 140415`, conductor
10051, rank 2), with `E(ℚ)_tors = 0`, `#Sel₂ = 4` and `Ш(E/ℚ)[2] = 0`. It is the first rank-two weak
BSD whose central zero comes from Gross's formula, and the template for the other seven pairs.
Stage plan in §7.

**A2. The rest of the Gross-zero family.** The same pipeline for the other seven pairs. Each needs its
own 2-descent (the 2-division field of the twist is that of the base curve: discriminant `−44` for
11a1, `−76` for 19a1, `−268` for 67a1, `−436` for 109a1 [V-PARI, `rank2/cubic11.py`, `cubic11.out`])
and an analytic certificate; (11, −47) needs two-sided enclosures (§2.4), and conductors up to
`1.15·10⁶` need `M` in the hundreds or thousands. Best done by generator after A1.

**A3. Rank-two consequences over `K = ℚ(√−23)`.** With `TwistFamily/TwistSum.lean`
(`rank W(K) = rank W(ℚ) + rank W^K(ℚ)`): `rank 19a1(K) = 0 + 2 = 2`, matching the order of vanishing
`0 + 2` of `L(19a1/K, s) = L(19a1, s)L(19a1⊗χ₋₂₃, s)`. A Lean statement of weak BSD over `K` would
need the factorisation of Mathlib's Euler product over `𝒪_K` (`WeakBSD` in `BSDBridge/Statements.lean`
is stated over any number field); that factorisation is not in the corpus (not searched in detail).

**A4. Strong-BSD reduction for 389a1** (§3): saturation `[E(ℚ):⟨(0,0),(−1,1)⟩] = 1` via explicit
height bounds (template `Index11/HeightBound.lean`), enclosures of `Reg`, `Ω`, `L″(1)/2`, and the two
theorems "`StrongBSD ↔ (Ш = 0 ∧ L″/2 = Ω·Reg)`" and "`StrongBSD → Ш = 0`". Moderate size; value is
in making precise which two classical unknowns remain.

**A5. `Ш(E₁₉,₋₂₃)[3] = 0` by 3-isogeny descent.** Plausible (the twist keeps the 3-isogenies of the
class); not sized. Skip unless A1 goes quickly.

### Needs named inputs

**B1. Weak BSD for 5077a1 (rank 3).** Pieces: rank 3 (done); `L‴(f,1) ≠ 0` by a one-sided
certificate (42 non-zero terms, margin about 22; needs the third-derivative analogue of `DerivSeries`,
`K₃(y) ≤ 6e^{−y}/y⁴`); parity from `a₅₀₇₇` via TauCeti's Atkin–Lehner theorem (as at 37 and 389);
`L′(f,1) = 0` from **N1 (GZK)** in the contrapositive with rank 3; and modularity of 5077a1 at level
5077, **N2**, or an in-corpus proof by the Honda/theta route (modular degree 1984 against 40 at 389;
423 Brandt classes against 33): large but not shown impossible, so N2 should not yet be named (owner's
rule). With both inputs it is a complete proof modulo GZK and modularity.

**B2. `Ш(389a1)[p^∞]` finite (or `Ш[p] = 0`) for specific good ordinary `p`** (Stein–Wuthrich's route).
Inputs: Kato's divisibility (Astérisque 295, Thm 17.4), Mazur's control theorem, the
Schneider/Perrin-Riou relation `ord_T char X ≥ corank`, and the construction and interpolation of the
MTT `p`-adic `L`-function. None is in Mathlib/TauCeti/corpus (§6); the whole Iwasawa-theoretic
framework would be inputs. Not recommended now.

**B3. `Ш(389a1)[3^∞]` finite via Kolyvagin's structure theorem with `ν = 1`.** Inputs: Kolyvagin
1991 (structure theorem), unless formalised on top of T019's depth-`n` Kolyvagin; a rigorous Kolyvagin
point `P₅` on 389a1 over the ring class field of conductor 5 of `ℚ(√−7)` (needs Heegner points at
level 389 through the theta parametrisation of `X0ThreeEightyNineCurve`; not costed). Long programme;
re-read Jetchev–Lauter–Stein before relying on `κ₅ ≠ 0`.

### Open classically

- **C1.** Finiteness of `Ш(E/ℚ)` for any `E` of rank `≥ 2`.
- **C2.** The leading-coefficient identity `L^{(r)}(E,1)/r! = Ω·Reg·#Ш·∏c_p/#tors²` for any `E/ℚ` of
  rank `≥ 2`, even modulo `Ш` (no Gross–Zagier formula for `L″` over number fields).
- **C3.** Weak BSD for any curve of analytic rank `≥ 4` (exact vanishing of `L″` or `L‴`); in
  particular `ord ≥ 4` for any specific curve.
- **C4.** Strong BSD for any curve of rank `≥ 2` (C1 + C2).
- **C5.** `ord = 2 ⇒ rank ≥ 1` (or `≥ 2`) in general: no construction of points in rank two.

---

## 6. Named-input candidates, with the searches behind "absent" (question 4)

Searches run 16 Dec 2026.

**Listing A: octo** (the `octo` command-line tool,
folder `tau-track`, `--scope everything -k 6`; installed DBs: core,
batteries, mathlib at `v4.37.0-rc1` = our toolchain; **no local DB**, so TauCeti and the corpus were
covered by grep instead). Queries and the best hit (distance):
- "Gross-Zagier formula height of Heegner point equals derivative of L-function": `naiveHeight_eq_logHeight` (0.867); nothing relevant.
- "Kolyvagin theorem analytic rank one implies Mordell-Weil rank one": `ModularForm.levelOne_weight_four_rank_one` (0.889); nothing relevant.
- "modularity theorem elliptic curve over Q is modular": level-one `E₄/E₆` results (≥ 0.861); nothing relevant.
- "canonical height Neron-Tate explicit bound difference naive height": `Height.mulHeight₁_sub_le`, `abs_logHeight_sym2x_sub_le` (naive-height lemmas only); no canonical height in Mathlib.
- "quadratic twist of a modular form by a Dirichlet character": only `MulChar`/`χ₄` results; Mathlib has no twist of modular forms (TauCeti does).
- "Kato Euler system Iwasawa main conjecture divisibility": nothing relevant (≥ 0.972).
- "p-adic L-function of an elliptic curve Mazur Tate Teitelbaum": only the complex `WeierstrassCurve.LFunction` (0.821), `ModularForm.L`.

**Listing B: grep at the TauCeti pin** (`tau-track/.lake/packages/TauCeti`,
commit `0ebf08ec`, `main-2026-12-01`) and Mathlib (`.lake/packages/mathlib`), `grep -rln`:
- `GrossZagier\|grossZagier\|Gross–Zagier\|Gross-Zagier`: TauCeti, four files, docstrings only
  (`FieldTheory/SquareClassGroup/Height.lean`, `NumberTheory/ArithmeticStatistics/ArithmeticFamily/Density.lean`:
  Burungale–Tian references; `AlgebraicGeometry/EllipticCurve/CanonicalHeight/Rational.lean`: height
  normalisation remark; `Analysis/SpecialFunctions/Legendre/SecondKind.lean`: the GZ Green function
  `Q_{s−1}`); Mathlib: none.
- `Kolyvagin`: TauCeti, eight files, docstring references and the Selmer-structure/unramified
  cohomology API (`RepresentationTheory/Homological/ContCohomology/SelmerStructure/…`,
  `LinearAlgebra/SelmerData.lean`); no theorem relating `L` to rank. Mathlib: none.
- `Kato`: only Kato's analysis (operators); no Euler system.
- `IsModular\|isModular\|modularity`: no elliptic-curve modularity statement in TauCeti or Mathlib
  (hits are modular lattices, Hodge theory).
- `padicLFunction\|pAdicLFunction\|MazurTate\|mazurTate`: none in either.
- `canonicalHeight`: TauCeti only (seven files listed in §3).
- TauCeti's BSD statement: `AlgebraicGeometry/EllipticCurve/BirchSwinnertonDyer/Statement.lean`
  ("The conjecture itself is not proved here").

**Listing C: corpus** (`tau-track/TauTrack`, deep-run worktree): `grep -rn "structure GrossZagier\|def GrossZagier\|GrossZagierFormula\|structure .*Kolyvagin\|def .*KolyvaginTheorem\|gross_zagier_kolyvagin"`:
only Kolyvagin's own machinery (`Kolyvagin/KolyvaginArgument.lean:55`, `KolyvaginSystem.lean:105`,
`ChebotarevStep.lean:69,83`, `SelmerSystem.lean:237`, …), which proves Kolyvagin's theorem given a
Heegner system; no Gross–Zagier formula. Earlier absence record for local heights and GZ:
`BSDLadder/BSD37LeadingCoeff.lean` docstring (8 Dec 2026). `git grep … origin/main` in morley-smith-formal:
one hit, a doc note (`docs/batches/S47-limits.md:190`) saying PaperLib has GZK only as a megatheorem.

**Listing D: external, `gh` to stdout** (code search is limited to 10 queries a minute; the empty
results below are genuine empties, rerun after the limit reset):
- `gh search code gross_zagier_kolyvagin --owner google-deepmind`: `PaperLib/NumberTheory/ModularityLifting/EllipticModularityCorollaries.lean`
  (megatheorem `WeierstrassCurve.gross_zagier_kolyvagin`, corollaries `…_rank_zero`, `…_rank_one`);
  read via `gh api …/contents/… -H "Accept: application/vnd.github.raw"`. A megatheorem is an axiom, not a proof.
- same file: `isModular_at_conductor` (a `megatheorem_corollary` of PaperLib's Hilbert-modularity megatheorem).
- `gh search code gross_zagier --repo anthropics/fermats-last-theorem`: none; `GrossZagier`, `Kolyvagin`,
  `canonicalHeight` in the same repo: none.
- `gh search code GrossZagier|Kolyvagin|gross_zagier --repo google-deepmind/formal-conjectures`: none.
- `gh search code GrossZagier --repo google-deepmind/formal-papers`: only a taxonomy JSON; `Kato` there:
  only Kato's PDE/semigroup theorems.
- `gh search code Kolyvagin --repo lsernau/grh-lean`: the cyclotomic Kolyvagin–Rubin bound
  (`grh-compact/src/Lib/Cyclotomic/Kolyvagin/…`), unrelated to elliptic curves.
- `gh search code modularity_of_semistableModel --repo anthropics/fermats-last-theorem`:
  `Theorems/Thm_WeierstrassCurve_modularity_of_semistableModel.lean`, and the definitions in
  `Definitions/Def_FLTPrelim_Modularity.lean` (read via `gh api`): `IsModular E` means an integral model
  `W` and a normalised eigenform `f` on `Γ₀(N)` for **some** `N` with `a_p(f) = a_p(W)` at primes good
  for `W` and prime to `N`. Proved there on a different toolchain; weaker than what an `L`-function at
  the conductor needs (no bad primes, no level).

### N1. Gross–Zagier–Kolyvagin in analytic rank ≤ 1 (needed by B1 only)

Exact statement (the shape of PaperLib's megatheorem, rank part only, in the corpus's vocabulary):

```lean
/-- Gross–Zagier (Invent. Math. 84, 1986); Kolyvagin (Izv. 1988; Grothendieck Festschrift II, 1990);
the auxiliary field by Bump–Friedberg–Hoffstein (Invent. Math. 102, 1990) or Murty–Murty
(Ann. of Math. 133, 1991); modularity by Wiles, Taylor–Wiles (1995), BCDT (2001). -/
def GZKRankLeOne : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] {F : ℂ → ℂ} {U : Set ℂ},
    LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U → (1 : ℂ) ∈ U →
    analyticOrderAt F 1 ≤ 1 → analyticOrderAt F 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞)
```

A narrower input suffices for B1: the same with `E := 5077a1` fixed. True; attributed; does not
contain the conclusion (`ord = 3` follows only with Lean's `rank = 3`, the sign, and the `L‴`
certificate). Why out of reach now: Kolyvagin's half is general in the corpus (given a Heegner
system), but the Gross–Zagier formula (heights of Heegner points, holomorphic projection, local
heights) is absent everywhere searched (Listings A–D), the corpus's own plan lists it as goal (3)
of the BSD road, and level-5077 Heegner points would need the modular parametrisation of degree 1984.

### N2. Modularity of 5077a1 at its conductor (needed by B1 only; not yet recommended)

```lean
structure Modularity5077 where
  f : HeckeRing.GL2.Newform 5077 2
  hχ : f.χ = 1
  coeff : ∀ n : ℕ, (qExpansion 1 f.toCuspForm).coeff n = (E5077Q.LFunction n : ℂ)
```

(the shape of S52's former `Modularity389`). Attribution: Wiles (Ann. of Math. 141, 1995) and
Taylor–Wiles (1995) for semistable curves (5077 is prime); Carayol (1986) for level equal to the
conductor. Verified elsewhere only in the weaker form of Listing D (Anthropic FLT). Absent in
Mathlib/TauCeti (Listing B). **Not genuinely out of reach**: the corpus proved the corresponding
statement at 389 (`coeffs389`, `traces389`, `coeff_eq_LFunction_389a1`), and the same route at 5077 is
larger (modular degree 1984, 423 Brandt classes, `dim S₂(Γ₀(5077)) = 422`) but unsized. By the owner's
rule it should be sized before being named.

### Not needed for A1

A1 names no input. For completeness, the inputs it does *not* need: GZK (the central zero is exact
from Gross's formula, which is a theorem in the corpus at level 19), modularity (the twist of the
level-19 newform), Kato.

---

## 7. Stage plan for A1 (sized for Lean tasks)

Working name `RankTwoTwist/` (or `TwistFamily/Rank2_19_23/`). Curve
`E := [0, 1, 1, −4937, 140415]`, `F := twistChiD 19 fund_m23 cusp19`, `N′ = 10051`.

- **Stage 0 (prerequisite, small).** Bring `GrossPrime/` from `deep/gross-prime` into the working branch
  (merge or rebase); confirm `twist_central_value_eq_zero_19_m23` and its imports build there under the
  memory cap.
- **Stage 1 (small; templates `S51/Rank389.lean`, `S51/Rank5077.lean`).** The curve: `Δ = −19³·23⁶`,
  `c₄`, nonsingular points `P₁ = (15, 264)`, `P₂ = (61, 264)`; `E(ℚ)_tors = 0` from `#E(𝔽₂) = 3`,
  `#E(𝔽₇) = 7`; `2 ≤ finrank` by the parity functionals at `p = 3` (`#E(𝔽₃) = 6`, pattern `(0,1)`) and
  `p = 13` (`#E(𝔽₁₃) = 18`, pattern `(1,1)`). Also the change of variables to
  `quadTwist curve19a1 (−23)` (`TwistSum.quadTwist_baseChange_eq_quadraticTwistOf`).
- **Stage 2 (medium; template `TwistFamily/TwistLFunction.lean`, `LFunction19.lean`).**
  `E.LFunction n = χ₋₂₃(n)·E19Q.LFunction n` for all `n`: generalise `LFunction_eq_chi8_mul_of_traces`
  from `χ₋₈` to `χ_{−q}`; good odd `p ≠ 23` by TauCeti's `frobeniusTrace_quadraticTwistOf`; `p = 2` and
  `p = 19` by point counts; `p = 23` by the additive criterion. Then `coeff = qExpansion F` via
  `qExpansion_twistChiD_coeff` and `modularity19`; entire continuation; uniqueness on any domain.
- **Stage 3 (small).** `twistChiD 19 fund_m23 cusp19 = FrickeLevel.twistForm cusp19 χ₋₂₃` (ext); `χ₋₂₃`
  primitive quadratic of level 23; `c₀ = −19` from `HalfDiffData` (`halfDiff_cusp_frickeGL_smul`);
  `χ₋₂₃(−19) = 1` by `decide`; hence `F(−1/(N′z)) = −N′z²F(z)` and `Λ(2 − s) = Λ(s)`.
- **Stage 4 (medium; generalise `BSDLadder/Rank389Mellin.lean` as `DerivSeries` generalised
  `Rank37Derivative`).** For any `F ∈ S₂(Γ)` with `F(−1/(Nz)) = −Nz²F(z)` and real coefficients,
  `|aₘ| ≤ Cm²`: `Λ″(1) = 2Σ aₘK(mx)`; with `L(F,1) = 0`, `L′(F,1) = 0` and `L″(F,1) = 2xΣ aₘK(mx)`
  (`Rank389Factor`); a rational certificate lemma (lower bound for `K(x)` by chords, upper bounds for
  `K(mx)` at the negative `aₘ` by tangents, tail by `K(y) ≤ 2e^{−y}/y³`).
- **Stage 5 (medium; generated).** The instance at `N′ = 10051`: `aₘ(F)` for `m ≤ 88` (point counts of
  19a1 at the 23 primes below 89, Hecke recursion, `χ₋₂₃(m)`), enclosures of `x = 2π/√10051` and
  `e^{−x}`; script-generated certificate with exact rationals (expected margin about 38 out of
  `S ≈ 51.9`). Output: `L″(F,1) ≠ 0` and `analyticOrderAt F 1 = 2`. A script in
  `scripts/numerics/` should recompute the certificate exactly, as the corpus does for `l389_calibrate.py`.
- **Stage 6 (large; templates `TwistFamily/ShaTwo19.lean` (1388 lines), `GenusOneBSD/Cubic76.lean`,
  `S51/ParityAtTwo.lean`).** `#Sel₂(E/ℚ) ≤ 4`: Selmer classes in `A(S, 2)` with `S` the primes above
  2, 19, 23 (`dim A(S,2) = 8` with class number 1 and unit rank 1); the norm condition (image
  `⟨−1, 2, 19, 23⟩`) leaves dimension 4; the local conditions at 23 (three degree-1 primes; Hensel roots
  of the 2-division cubic in `ℤ₂₃`; `E(ℚ₂₃)[2] = (ℤ/2)²`, local image of dimension 2) and at 19
  (non-split `I₃`; adapt ShaTwo19's split case) and, if needed, at 2 (`ParityAtTwo`) and `ℝ`
  (`Δ < 0`, `E(ℝ)` connected) cut it to 2. A script should first compute which conditions are
  actually needed, as `descent_389_5077.py` did for 389a1. Then `card_selmerGroup₂_eq` with
  `r ≥ 2` gives `r = 2`, `E(ℚ)[2] = 0`, `Ш(E/ℚ)[2] = 0`, `#Sel₂ = 4`. This is the stage to send to the
  Gemini queue (`formal-workshop/tasks/`).
- **Stage 7 (small).** Assembly: `analyticOrderNatAt G 1 = 2 = finrank` for every continuation `G`;
  `FormalConjectures.WeakBSD E` via `weakBSD_of_analyticOrderAt_eq_finrank`; entry in
  `BSDBridge/WeakBSDCurves.lean`; `#print axioms`.
- **Stage 8 (optional).** Generator for the other pairs (A2); `rank 19a1(K) = 2` over `K = ℚ(√−23)`
  (A3); `Ш[3]` by 3-isogeny descent (A5).

Stages 1–3 and 7 are a few hundred lines each, with direct templates. Stage 4 is about the size of
`Rank389Mellin` + `Rank389Integrals` (roughly 700 lines, mostly copy-and-generalise). Stage 5 is
generated. Stage 6 is the only stage without a near-identical template.

---

## 8. What I did not verify

- The classical references in §1 tagged [recalled] were not re-read (in particular the exact
  method of Buhler–Gross–Zagier for `L′ = 0`, the hypotheses of W. Zhang's theorem, and whether
  Jetchev–Lauter–Stein proves or only supports Kolyvagin's conjecture for 389a1).
- The Stein–Wuthrich statements are the corpus reader's summary (`docs/S51-SOURCES.md` §9).
- No Lean was built; "exists" means the declaration is in the file at the stated path, plus the
  recorded axiom checks cited in §0.
- `bnfinit` class numbers are GRH-conditional in PARI; the corpus proves class number 1 for the
  discriminant-`−76` field in Lean (`Cubic76.lean`).
