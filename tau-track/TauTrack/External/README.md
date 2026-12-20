# External: the order of Ш with cited theorems as inputs

Opened 20 December 2026. This folder holds statements that take theorems from the literature as
explicit hypotheses, the checks of those theorems' hypotheses in Lean, and the documents and
scripts that go with them. Nothing outside this folder imports it.

## The question

Let E be one of 17a1, 73a1, 89b1, 113a1, of prime level N. Let q ≡ 3 (mod 4) be a prime with N
inert in ℚ(√−q), and let W be the twist of E by −q. The workshop proves, for every such q
([`OddBSD.lean`](../Corners/InertTwists/OddBSD.lean)),

    StrongBSD(W)  ⟺  #Ш(W) = B²,        B = A/2,

where A is the amplitude of a ternary theta series on the definite quaternion lattices of level
N, and B is odd. The question is the order of Ш(W).

## Three layers

**1. Proved in the workshop, for every member.**
[`Statement.lean`](Statement.lean), `order_test`, from the four `nonvanishing` theorems of
[`FourNonvanishing.lean`](../Corners/InertTwists/FourNonvanishing.lean):

* Ш(W) is finite, of odd order;
* strong BSD for W holds exactly when v_p(#Ш(W)) = 2 v_p(B) at every odd prime p.

**2. Proved here from stated hypotheses.** `PrimaryParts N q W A` consists of three statements
about W:

| Field | Statement |
|---|---|
| `upper` | v_p(#Ш) ≤ 2 v_p(B) at every odd prime p ≠ q |
| `upper_twist` | v_q(#Ш) ≤ 2 v_q(B) |
| `lower` | 2 v_p(B) ≤ v_p(#Ш) at every odd prime p ≠ N |

From them (`order_of_parts`, and `order17`, `order73`, `order89`, `order113` for the families):

* #Ш(W) divides B², and B² / #Ш(W) is a power of N;
* strong BSD for W is the single equation v_N(#Ш(W)) = 2 v_N(B);
* if N ∤ B, then #Ш(W) = B² and strong BSD holds for W.

**3. The cited theorems that give the hypotheses.** Two of the facts they need are theorems of
the workshop: L(W, 1) ≠ 0 with L(W, 1)/Ω_W = B²
([`GrossCentral.lean`](../Corners/InertTwists/GrossCentral.lean)), and the surjectivity of the
mod p Galois representation of W for every odd p
([`OddImage.lean`](../Corners/InertTwists/OddImage.lean)). The reduction types are those of a
twist by −q of a curve of conductor N: good outside N and q, multiplicative at N, additive at
q. Their check in Lean is listed under "What is not done".

| Primes | Field | Source | Status of the source |
|---|---|---|---|
| odd p ≠ q | `upper` | Stein–Wuthrich, Theorem 8.1 (attributed there to Kato, Perrin-Riou, Schneider) | published |
| p ∤ 2Nq, W ordinary at p | `lower` | Skinner–Urban, Theorems 3.33 and 3.35, as applied in Banwait–Huang, Proposition 2.9, case 2 | published |
| p ∤ 2Nq, W supersingular at p | `lower` | Burungale–Skinner–Tian–Wan, Corollary 10.2 (needs a_p(E) = 0) | preprint |
| p = q, with q ≥ 5 and E ordinary at q | `upper_twist`, `lower` | Burungale–Skinner–Tian–Wan, Theorem 9.21(c), with Kato's descent, as applied in Banwait–Huang, Proposition 2.9, case 1 | preprint |
| p = N | none for `lower` | the multiplicative case of Banwait–Huang, Proposition 2.9, asks for a second prime exactly dividing the conductor, and the conductor of W is N q² | open |

A lower bound is used only at the primes dividing B.

## Sources

* W. Stein, C. Wuthrich, *Algorithms for the arithmetic of elliptic curves using Iwasawa
  theory*, Math. Comp. 82 (2013). Theorem 8.1: if L(E, 1) ≠ 0 then Ш(E/ℚ) is finite and its
  order divides C · (L(E, 1)/Ω_E) · (#E(ℚ)_tors)² / ∏ c_v, where C is a product of a power of
  2, powers of primes of additive reduction and powers of primes at which the mod p
  representation is not surjective.
* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004).
* C. Skinner, E. Urban, *The Iwasawa main conjectures for GL₂*, Invent. Math. 195 (2014).
* A. Burungale, C. Skinner, Y. Tian, X. Wan, *Zeta elements for elliptic curves and
  applications*, arXiv:2409.01350.
* B. Banwait, X. Huang, *On the identification of elliptic curves that admit infinitely many
  twists satisfying the Birch–Swinnerton-Dyer conjecture*, arXiv:2601.16044, to appear in the
  proceedings of ANTS XVII. Proposition 2.9 collects the p-part of the formula in analytic rank
  zero by reduction type, for quadratic twists of semistable curves; Remark 2.11 records which
  cases rest on unpublished work.

## What is not done

* The cited theorems are not formalised. They are to be stated in general form, for every
  elliptic curve satisfying the hypotheses of the source, in `Sources.lean`.
* The hypotheses of each cited theorem are to be checked for W in Lean: the reduction type of W
  at every prime, the ordinary reduction of E at q, and the ramification of the mod p
  representation at N. Until then `PrimaryParts` is a hypothesis about W.
* The lower bound at p = N. It matters only when N divides B.

## The criterion on the members with q < 3000

[`scripts/criterion_table.py`](scripts/criterion_table.py) counts points to obtain a_q(E) and
reads B from the workshop's amplitude table. The conditions are q ≥ 5, q ∤ a_q(E) and N ∤ B.

| Level | Members | Meeting the conditions | Of those, with \|B\| > 1 |
|---|---:|---:|---:|
| 17 | 111 | 104 | 52 |
| 73 | 115 | 115 | 61 |
| 89 | 110 | 109 | 61 |
| 113 | 108 | 107 | 51 |
| total | 444 | 435 | 225 |

The members that fail are q = 3 at levels 17, 89 and 113, and six members at level 17 with
a_q(E) = 0. The rows are in [`docs/criterion_table.tsv`](docs/criterion_table.tsv). At q = 431
all four families meet the conditions, with |B| = 1, 3, 1, 3.

## Checks

`Statement.lean` was elaborated on 20 December 2026 against compiled outputs of the same
sources, and `#print axioms` on its twelve theorems reports `propext`, `Classical.choice` and
`Quot.sound` only. It has not been through a full build.
