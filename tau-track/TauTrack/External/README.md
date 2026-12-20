# External: the order of Ш with cited theorems as inputs

Opened 20 December 2026. This folder is for statements that take theorems from the literature
as explicit hypotheses, and for the documents and scripts that go with them. The checks of
those theorems' hypotheses in Lean are to be added here. Nothing outside this folder imports it.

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

## Three layers

**1. Proved in the workshop, for every member.** From the four `nonvanishing` theorems of
[`FourNonvanishing.lean`](../Corners/InertTwists/FourNonvanishing.lean):

* Ш(W) is finite, of odd order, and strong BSD for W holds exactly when
  v_p(#Ш(W)) = 2 v_p(B) at every odd prime p (`order_test` in [`Statement.lean`](Statement.lean));
* #Ш(W) divides b², where b is an odd integer, half the coordinate of a Heegner trace over an
  auxiliary imaginary quadratic field (`TraceResult.linear_level` in
  [`LinearSelmer.lean`](../Corners/InertTwists/LinearSelmer.lean)). The comparison of b with B
  is not proved, so this is not yet the bound #Ш(W) ∣ B².

**2. Proved here from stated hypotheses.** `PrimaryParts N q W A` consists of three statements
about W:

| Field | Statement |
|---|---|
| `upper` | v_p(#Ш) ≤ 2 v_p(B) at every odd prime p ≠ q |
| `upper_twist` | v_q(#Ш) ≤ 2 v_q(B) |
| `lower` | 2 v_p(B) ≤ v_p(#Ш) at every odd prime p ≠ N |

For a curve carrying a `TraceResult`, `order_of_parts` derives `Conclusions N W A` from them:

* #Ш(W) divides B², and B² / #Ш(W) is a power of N;
* strong BSD for W is the single equation v_N(#Ш(W)) = 2 v_N(B);
* if N ∤ B, then #Ш(W) = B² and strong BSD holds for W.

`order17`, `order73`, `order89` and `order113` state, for every member of each family, that
Ш(W) is finite of odd order and that `PrimaryParts` gives `Conclusions`.

**3. The cited theorems that give the hypotheses.** They are not stated in Lean yet. The facts
about W that they use:

* L(W, 1) ≠ 0 and L(W, 1)/Ω_W = B², with Ω_W Tau Ceti's `minimalRealPeriod`
  ([`GrossCentral.lean`](../Corners/InertTwists/GrossCentral.lean));
* ∏ c_v(W) = 4 and #W(ℚ)_tors = 2
  ([`FamilyFactors.lean`](../Corners/InertTwists/FamilyFactors.lean)), so the quantity
  (L(W, 1)/Ω_W) · #W(ℚ)_tors² / ∏ c_v of the sources is B². A different normalisation of the
  real period changes it by a power of 2, which does not affect the odd primes;
* the mod p Galois representation of W is surjective for every odd p
  ([`OddImage.lean`](../Corners/InertTwists/OddImage.lean));
* the reduction types of a twist by −q of a curve of conductor N: good outside N and q (at 2
  because −q ≡ 1 (mod 4)), multiplicative at N, additive at q. Their check in Lean is listed
  under "What is not done".

| Primes | Field | Source | Status of the source |
|---|---|---|---|
| odd p ≠ q | `upper` | Stein–Wuthrich, Theorem 8.1 (attributed there to Kato, Perrin-Riou, Schneider) | published |
| p ∤ 2Nq, W ordinary at p | `lower` | Skinner–Urban, Theorem 2(a) of the introduction; also Skinner, Theorem C | published |
| p ∤ 2Nq, W supersingular at p | `lower` | Burungale–Skinner–Tian–Wan, Corollary 10.2 | preprint |
| p = q | `upper_twist`, `lower` | Burungale–Skinner–Tian–Wan, Theorem 9.21(c), with Kato's descent, as applied in Banwait–Huang, Proposition 2.9, case 1 | preprint |
| p = N | `lower` | no source among those below | |

Notes on the rows.

* **Ordinary p.** Skinner–Urban's theorem asks for good ordinary reduction at p, a surjective
  mod p representation, and a prime other than p that exactly divides the conductor and at
  which the mod p representation is ramified. For W that prime is N: the minimal discriminant
  has valuation 4, 2, 2, 2 at N for the four families, which no odd p divides.
* **Supersingular p.** Corollary 10.2 asks for a_p(E) = 0, squarefree conductor of E and a twist
  of discriminant prime to Np. For p ≥ 5 a supersingular prime has a_p = 0. At p = 3,
  a_3(E) = 0 for 17a1 and 73a1, while 89b1 and 113a1 have a_3(E) = 2 and are ordinary at 3.
* **p = q.** Theorem 9.21(c) asks for q ∤ 6N, E ordinary at q, an irreducible mod q
  representation and a prime exactly dividing N, away from the twist, at which it is ramified.
  This is the only source for `upper_twist`, and it is where the conditions q ≥ 5 and "E
  ordinary at q" of the criterion below come from. Its clause for twists is proved there by
  indicating the changes to the argument of Skinner–Urban.
* **p = N.** Skinner's Theorem C, the multiplicative case of Banwait–Huang's Proposition 2.9,
  asks for a prime other than p of multiplicative reduction at which the mod p representation
  is ramified. W has multiplicative reduction at N only. The sources read for this row on 20
  December 2026 are the ones listed below.
* A lower bound is used only at the primes dividing B. A member with |B| = 1 uses `upper` and
  `upper_twist` alone.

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
  applications*, arXiv:2409.01350v2.
* B. Banwait, X. Huang, *On the identification of elliptic curves that admit infinitely many
  twists satisfying the Birch–Swinnerton-Dyer conjecture*, arXiv:2601.16044v3; the arXiv
  listing gives it as to appear at ANTS XVII. Proposition 2.9 collects the p-part of the
  formula in analytic rank zero by reduction type, for quadratic twists of semistable curves;
  Remark 2.11 records which cases rest on unpublished work.

## What is not done

* The cited theorems are not formalised. They are to be stated in general form, for every
  elliptic curve satisfying the hypotheses of the source, in `Sources.lean`.
* The hypotheses of each cited theorem are to be checked for W in Lean: the reduction type of W
  at every prime, the ordinary reduction of E at q, and the valuation of the minimal
  discriminant at N. Until then `PrimaryParts` is a hypothesis about W.
* The lower bound at p = N. It matters only when N divides B.

## The criterion on the members with q < 3000

The conditions are q ≥ 5, q ∤ a_q(E) and N ∤ B. The first two are the hypotheses of the source
for `upper_twist`; the third makes the missing lower bound at N unnecessary.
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
ordinary reduction dividing B, so their lower bounds come from the published sources; 82 have a
supersingular prime dividing B; in none does q divide B. The rows, with the primes dividing B,
are in [`docs/criterion_table.tsv`](docs/criterion_table.tsv). At q = 431 all four families
meet the conditions, with |B| = 1, 3, 1, 3.

## Checks

On 20 December 2026 `Statement.lean` was elaborated with the workshop's Lean toolchain against
compiled outputs of the modules it imports, and `#print axioms` on each of its eighteen
theorems reports `propext`, `Classical.choice` and `Quot.sound` only. It has not been built
with `lake build`.
