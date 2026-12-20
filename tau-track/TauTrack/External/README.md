# External: the order of Ш with cited theorems as inputs

Opened 20 December 2026. This folder is for statements that take theorems from the literature
as explicit hypotheses, the checks in Lean that the families meet those theorems' hypotheses,
and the documents and scripts that go with them. Nothing outside this folder imports it.

[`Headline.lean`](Headline.lean) has the statements in one place, and
[`docs/verification.md`](docs/verification.md) records how to check them and which checks were
run.

## The question

Let E be one of 17a1, 73a1, 89b1, 113a1, of prime level N. Let q ≡ 3 (mod 4) be a prime with N
inert in ℚ(√−q), and let W be the twist of E by −q. For every such q the workshop proves

    StrongBSD(W)  ⟺  #Ш(W) = B²,        B = A/2,

where A is the amplitude of a ternary theta series on the definite quaternion lattices of level
N, and B is odd. The equivalence is `FamilyData.strong_iff_card`, and `odd_twist17`,
`odd_twist73`, `odd_twist89`, `odd_twist113` give `FamilyData` for every member
([`OddBSD.lean`](../Corners/InertTwists/OddBSD.lean)). In the Lean statements the inertness of
N is `¬ IsSquare (N : ZMod q)`, the same condition by quadratic reciprocity, and W is
`E.quadraticTwistOf t n` with t² − 4n = −q. The question is the order of Ш(W).

## The result

Write `Cited` for the conjunction of four statements from the literature, each a proposition
about every elliptic curve over ℚ that meets the hypotheses of its source
([`Sources.lean`](Sources.lean)). None of them is proved here and none is an axiom.

**Theorem** (`criterion73`, `criterion89`, `criterion113`, `criterion17` in
[`Criterion.lean`](Criterion.lean)). Assume `Cited`. Let W be a member of one of the families
with q ≥ 5, and at level 17 with q ≡ 7 (mod 8), or more generally with 17a1 ordinary at q.
Then:

* #Ш(W) divides B², and B² / #Ш(W) is a power of N;
* strong BSD for W is the single equation v_N(#Ш(W)) = 2 v_N(B);
* if N ∤ B, then #Ш(W) = B² and strong BSD holds for W.

For every prime q ≡ 431 (mod 99,845,896) this holds for the twists of all four base curves at
once, and such primes exist above every bound (`criterion_of_progression`, `progression`).

Without `Cited`, for every member: Ш(W) is finite of odd order (`order17`, `order73`,
`order89`, `order113` in [`Statement.lean`](Statement.lean)).

## The files

| File | Content | Uses `Cited` |
|---|---|---|
| [`Statement.lean`](Statement.lean) | `PrimaryParts`, three bounds on the odd primary parts of Ш(W); `Conclusions`; `order_of_parts`: `PrimaryParts` gives `Conclusions` | no |
| [`Vocabulary.lean`](Vocabulary.lean) | reduction types, the trace a_p and the valuation of the minimal discriminant, for a rational curve at a prime | no |
| [`BaseCurves.lean`](BaseCurves.lean) | the four base curves: semistable, good away from N, multiplicative at N, v_N(Δ) = 4, 2, 2, 2, a_3 = 0, 0, 2, 2 | no |
| [`Reduction.lean`](Reduction.lean) | every member W: good away from N and q, non-split multiplicative at N with the valuation of E, additive at q, a_p(W) = χ(p) a_p(E) | no |
| [`Ordinary.lean`](Ordinary.lean) | E is ordinary at q: every q ≥ 5 at levels 73, 89, 113; q ≡ 7 (mod 8) at level 17 | no |
| [`Progression.lean`](Progression.lean) | the primes q ≡ 431 (mod 99,845,896) meet all conditions for all four curves | no |
| [`Sources.lean`](Sources.lean) | the four cited statements as propositions | defines it |
| [`Criterion.lean`](Criterion.lean) | `parts_of_cited`: `Cited` gives `PrimaryParts`; the theorem above | as a hypothesis |
| [`UnitCases.lean`](UnitCases.lean) | `unit17`, `unit73`, `unit89`, `unit113`: a member with \|B\| = 1 has #Ш(W) = 1 and strong BSD, from `KatoBound` and `AdditiveTwistFormula` | two of the four |
| [`PrimeCases.lean`](PrimeCases.lean) | `prime_half`: a member with \|B\| a prime p ∤ 2Nq has #Ш(W) = p² and strong BSD, from `KatoBound`, `AdditiveTwistFormula` and one formula at p | three of the four |
| [`ExampleAmplitudes.lean`](ExampleAmplitudes.lean), [`ExampleTraces.lean`](ExampleTraces.lean) | amplitudes of ten members and four traces of Frobenius, evaluated | no |
| [`Examples.lean`](Examples.lean) | ten members with #Ш(W) = 1, 9 or 25 and strong BSD, each from the statements it uses | as hypotheses |
| [`Headline.lean`](Headline.lean) | the statements in one place, for the Ш of the BSD statement: `Unconditional` with no hypotheses, `UnderCited` from `Cited`, three members | as a hypothesis |

[`docs/family-facts-checks.md`](docs/family-facts-checks.md) lists the statements and axiom
dependencies of the five modules of local facts.

## The cited statements

| Proposition | Source | Status of the source | Used for |
|---|---|---|---|
| `KatoBound` | Stein–Wuthrich, Theorem 8.1 (attributed there to Kato, Perrin-Riou, Schneider) | published | the upper bound at every odd p ≠ q |
| `OrdinaryFormula` | Skinner–Urban, Theorem 2(a) of the introduction | published | the lower bound at ordinary p ∤ 2Nq dividing B |
| `SupersingularFormula` | Burungale–Skinner–Tian–Wan, Corollary 10.2, the clause for twists | preprint | the lower bound at supersingular p ∤ 2Nq dividing B |
| `AdditiveTwistFormula` | Banwait–Huang, Proposition 2.9, case 1, which applies Burungale–Skinner–Tian–Wan, Theorem 9.21(c), and Kato's descent | preprint | both bounds at p = q |

The facts about W that the four statements are applied to, all proved in the workshop:

* L(W, 1)/Ω_W = B² ≠ 0, with Ω_W Tau Ceti's `minimalRealPeriod`, the integral of |ω| over
  W(ℝ) for a global minimal equation
  ([`GrossCentral.lean`](../Corners/InertTwists/GrossCentral.lean));
* ∏ c_v(W) = 4 and #W(ℚ)_tors = 2
  ([`FamilyFactors.lean`](../Corners/InertTwists/FamilyFactors.lean));
* the mod p representation of W is surjective for every odd p
  ([`OddImage.lean`](../Corners/InertTwists/OddImage.lean));
* the reduction types of W and of E, the trace formula, and the ordinary reduction of E at q
  (the files above).

Where the Lean propositions differ from their sources, the Lean hypothesis is the stronger one,
so the proposition is implied by the source. The differences are listed at the head of
[`Sources.lean`](Sources.lean). The main one: a source asks for a prime ℓ ≠ p exactly dividing
the conductor at which the mod p representation is ramified, and the proposition asks for a
prime ℓ ≠ p of multiplicative reduction with p ∤ v_ℓ(Δ_min). The two are equivalent by Tate's
uniformisation. For W that prime is N, where the valuation is 4, 2, 2 or 2.

Notes.

* A lower bound is used only at the primes dividing B. A member with |B| = 1 uses `KatoBound`
  and `AdditiveTwistFormula` alone (`parts_of_unit`).
* `AdditiveTwistFormula` is the only source for the bound at q. Its conditions are the
  conditions q ≥ 5 and "E ordinary at q" of the theorem. The clause for twists of Theorem
  9.21(c) is proved in its source by indicating the changes to the argument of Skinner–Urban.
* **p = N.** None of the sources listed below gives a lower bound at N for W. Skinner's
  Theorem C, the multiplicative case of Banwait–Huang's Proposition 2.9, asks for a prime
  other than p of multiplicative reduction at which the mod p representation is ramified, and
  W has multiplicative reduction at N only. These are the sources read for this on 20 December
  2026. This is why the theorem gives the order of Ш(W) only when N ∤ B.
* **A possible route at p = N**, not checked here and not stated in the papers concerned. The
  proof of Theorem A in Skinner's paper (its Section 3.1) uses the second prime only to quote
  the main conjecture for the members of a Hida family, which are forms of level prime to p and
  weight greater than 2. A. Burungale, F. Castella, C. Skinner, *Base change and Iwasawa Main
  Conjectures for GL₂*, arXiv:2405.00270v2, prove the main conjecture at a good ordinary prime
  p > 3 without a second prime, for elliptic curves and forms of weight 2; R. Xu, *Zeta
  elements for p-ordinary modular forms over imaginary quadratic fields and applications*,
  arXiv:2609.38558v1 (a preprint of 29 September 2026), does so for ordinary forms of even
  weight and level prime to p ≥ 5, under absolute irreducibility and an image condition. For W
  at p = N those forms have level q². Whether Skinner's argument goes through with that
  theorem in place of Skinner–Urban's, and so gives the formula at N for W, is the open point.
* The last sentence of Corollary 10.2 is read as the corollary for the twisted form, with the
  hypothesis on the order of vanishing taken for the twist, as in case (4) of Banwait–Huang's
  Proposition 2.9. The base curves of the four families also have L(E, 1) ≠ 0.

## Sources

* W. Stein, C. Wuthrich, *Algorithms for the arithmetic of elliptic curves using Iwasawa
  theory*, Math. Comp. 82 (2013), no. 283, 1757–1792. Theorem 8.1: if L(E, 1) ≠ 0 then Ш(E/ℚ)
  is finite and its order divides C · (L(E, 1)/Ω_E) · (#E(ℚ)_tors)² / ∏ c_v, where C is a
  product of a power of 2, powers of primes of additive reduction and powers of primes at which
  the mod p representation is not surjective.
* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), 117–290.
* C. Skinner, E. Urban, *The Iwasawa main conjectures for GL₂*, Invent. Math. 195 (2014),
  1–277. Theorem 2(a): for p odd, E with good ordinary reduction at p, a surjective mod p
  representation and a prime q ≠ p exactly dividing the conductor at which it is ramified, if
  L(E, 1) ≠ 0 then |L(E, 1)/Ω_E|_p⁻¹ = #Ш(E/ℚ)_p · ∏ c_ℓ(E).
* C. Skinner, *Multiplicative reduction and the cyclotomic main conjecture for GL₂*, Pacific J.
  Math. 283 (2016), 171–200. Theorem C: the same formula for p ≥ 3 of good ordinary or
  multiplicative reduction, E[p] irreducible, and a prime q ≠ p of multiplicative reduction at
  which E[p] is ramified.
* A. Burungale, C. Skinner, Y. Tian, X. Wan, *Zeta elements for elliptic curves and
  applications*, arXiv:2409.01350v2. Corollary 10.2: for a newform of weight 2 and squarefree
  level N and a prime p ∤ 2N with a_p = 0, the p-part of the formula in analytic rank at most
  one, and the same for its twists by quadratic fields of discriminant prime to Np.
* B. Banwait, X. Huang, *On the identification of elliptic curves that admit infinitely many
  twists satisfying the Birch–Swinnerton-Dyer conjecture*, arXiv:2601.16044v3; the arXiv
  listing gives it as to appear at ANTS XVII. Proposition 2.9 collects the p-part of the
  formula in analytic rank zero by reduction type, for quadratic twists of semistable curves;
  Remark 2.11 records which cases rest on unpublished work.

## What is not done

* The four cited statements are not formalised. They are hypotheses of the theorem.
* The lower bound at p = N. It matters only when N divides B.
* At level 17 with q ≡ 3 (mod 8), the ordinary reduction of 17a1 at q is a hypothesis
  (`criterion17_of_ordinary`); it fails for six members with q < 3000.
* The amplitude is evaluated in Lean for ten members ([`Examples.lean`](Examples.lean),
  [docs/examples-checks.md](docs/examples-checks.md)). For the other members the statements are
  in terms of B.

## The members with q < 3000

The conditions are q ≥ 5, q ∤ a_q(E) and N ∤ B. No member with q < 3000 has N ∣ B.
[`scripts/criterion_table.py`](scripts/criterion_table.py) counts points to obtain a_q(E) and
reads B from the workshop's amplitude table.

| Level | Members | Meeting the conditions | Of those, with \|B\| > 1 |
|---|---:|---:|---:|
| 17 | 111 | 104 | 52 |
| 73 | 115 | 115 | 61 |
| 89 | 110 | 109 | 61 |
| 113 | 108 | 107 | 51 |
| total | 444 | 435 | 225 |

The members that fail are q = 3 at levels 17, 89 and 113, and six members at level 17 with
a_q(E) = 0. Of the 225 members with |B| > 1 that meet the conditions, 143 have only primes of
ordinary reduction dividing B, so `SupersingularFormula` is not used for them; 82 have a
supersingular prime dividing B; in none does q divide B. The rows, with the primes dividing B,
are in [`docs/criterion_table.tsv`](docs/criterion_table.tsv). At q = 431 all four families
meet the conditions, with |B| = 1, 3, 1, 3.

## Checks

On 20 December 2026 the fourteen Lean modules of this folder were built with `lake build`, one
module at a time under an 8 GB memory cap, in a separate checkout that reused compiled outputs
of the unchanged modules they import. In that checkout `#print axioms` reports `propext`,
`Classical.choice` and `Quot.sound` only, for each public theorem of the folder: sixty-six in
the first eight modules, forty-one in the five modules of members, and fourteen in
`Headline.lean`. The theorems of `Headline.lean` were also exported and checked by two
checkers outside Lean, and the BSD statements were proved equal to those of
`google-deepmind/formal-conjectures` against upstream's own file. The record, with hashes, is
[docs/verification.md](docs/verification.md).
