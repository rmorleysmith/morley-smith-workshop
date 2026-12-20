# Which hypotheses enter the definite tower?

[First reciprocity at nonordinary three](FIRST-RECIPROCITY.md#4-what-is-available-at-nonordinary-three)
matches the fixed local equations to the 94-page text, including the
remaining distinction between finite and patched quantifiers.

[Conductor pairs](CONDUCTOR-PAIRS.md) · [STRUCTURES](STRUCTURES.md) §§1.114, 1.253, 1.316, 1.349, 1.372, 1.458–1.469

[Version concordance](CONDUCTOR-PAIRS.md#4-the-finite-and-patched-statements) gives the v3 and author-version numbers for the finite derivatives and distinguishes the patched reciprocity laws.

[Arithmetic layers](ARITHMETIC-LAYERS.md) · [Finite tower](DEFINITE-TOWER.md) · [Conductor derivatives](RANK-BEYOND-THREE.md) · [Four families](PRIME-TWIST-FAMILIES.md)

This is a literature map. The cited theorems have their own arithmetic
hypotheses. The workshop proves the finite implications from its stated
inputs. In particular, an abstract system of indices and orders alone
cannot certify that the indices label CM points.

[Two passes](TWO-PASSES.md#which-reciprocity-is-proved) distinguishes
the projected reciprocity hypothesis from the version using actual
local Tate pairings. Neither version here asserts that an unconditional
source supplies the finite classes. [Secondary descent](SECONDARY-DESCENT.md)
uses the auxiliary split Heegner system.

## 1. Three different prime conditions

Write $N$ for the base conductor, $K=\mathbb Q(\sqrt{-q})$, $p$ for
the coefficient prime, $\ell$ for a new rational prime and $k$ for
the desired precision. The four families have $N^+=1$, $N^-=N$
and a single inert prime in the discriminant of the quaternion algebra.

| Source | Prime condition and use |
|---|---|
| [Howard, §2.2](https://arxiv.org/pdf/1202.6353#page=4) | At a place of $K$ outside the exceptional set, its norm differs from 1 modulo $p$ and the eigenvalues are 1 and that norm. For an inert rational prime the norm is $\ell^2$. |
| [Kim, §4.1.2](https://arxiv.org/pdf/2203.12161#page=11) | Take $\ell\ne p$ inert with unramified representation, $\ell^2\not\equiv1\bmod p$ and $a_\ell\equiv\pm(\ell+1)\bmod p^k$. This gives no sites for $p=3$. |
| [Sweeting, Definition 4.6.2](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=39) | For finite level raising require $\ell\nmid 2pN$, $\ell\not\equiv1\bmod p$ and $a_\ell\equiv\epsilon_\ell(\ell+1)\bmod\pi^k$, with chosen sign. Impose inertness as well in the CM construction. |

At $p=3$ the last residue condition allows $-1$. If both $\ell+1$ and
$a_\ell$ vanish at the working precision then either sign works.
[Signed Frobenius bases](../tau-track/TauTrack/Corners/InertTwists/BipartiteThree.lean)
give finite linear algebra in this case. Squaring rational Frobenius
can erase the distinction over $K$. The choice of line matters.

Sweeting's [Definitions 3.1.2 and 3.1.4](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=20)
use a **nonconstant ultraprime**, inert in $K$, with cyclotomic value
$\chi\not\equiv1\bmod p$ and eigenbasis with eigenvalues
$\epsilon,\chi\epsilon$ over the coefficient ring. The second line
defines the ordinary local condition. A [support in §3.2](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=21)
assigns one sign to each underlying prime. Including the same prime
twice with opposite signs would give a different indexing set. Passing
from finite sites to this patched construction and comparing local
conditions require additional arguments.

## 2. Why 73 and 89 behave differently at three

Use the [94-page author preprint](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=2).
[Sweeting's research page](https://sweeting.scholar.princeton.edu/research)
lists this work among her preprints and flags differences from arXiv.
The [49-page arXiv v3](https://arxiv.org/abs/2012.11771v3) has materially
different assumptions. The references to Sweeting here use the longer text.

[Theorem D](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=4) concerns a non-CM weight-two newform of trivial
character. Besides the inert/split factorization with squarefree $N^-$
and odd $\nu(N^-)$, it asks for $p\nmid 2N\operatorname{disc}K$,
$\operatorname{disc}K\ne-3,-4$, a nonidentity scalar in the integral
$G_{\mathbb Q}$ image and [Condition ♢](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=3). This last
condition requires absolute residual irreducibility, excludes induction
from $\mathbb Q(\sqrt{-3})$ at three, requires a prime dividing the
level exactly once when $p$ is inert, and requires **ordinarity**.
The level condition holds automatically here. [Root.full and Root.no_character](../tau-track/TauTrack/Corners/InertTwists/DefiniteCharacters.lean)
give full residual image for the original elliptic curves at every odd
prime and exclude a residual character quotient over **any** quadratic
extension, even allowing values in a larger field. The upper shear
fixes one basis vector and adds it to the other. A covector scaled by
that shear must vanish on the fixed vector. The lower shear exchanges
the roles. In particular, the restriction to the Eisenstein field
cannot have the coordinate quotient supplied by a character induction.
Applying this elliptic calculation to the modular theorem still requires
the representation comparison. Its integral scalar hypothesis also
needs separate justification.

[DefiniteTraces](../tau-track/TauTrack/Corners/InertTwists/DefiniteTraces.lean)
checks both point counts and the corresponding newform coefficients.
The last column uses the quaternionic weights $w_i=\#R_i^\times/2$.

| $N$ | $a_3$ | $a_5$ | $3\mid w_i$ for some $i$ |
|---|---:|---:|---|
| [17](../tau-track/TauTrack/TernarySplit/Q17Orders.lean) | 0 | −2 | yes |
| [73](../tau-track/TauTrack/TernarySplit/Q73Orders.lean) | 0 | 2 | no |
| [89](../tau-track/TauTrack/TernarySplit/Q89Orders.lean) | 2 | −2 | yes |
| [113](../tau-track/TauTrack/TernarySplit/Q113Orders.lean) | 2 | 2 | yes |

Thus $(73,-31)$ is inert and nonordinary at three, whereas $(89,-23)$
is split and ordinary. Both have $|B|=3$. The example $(17,-227)$
is inert and ordinary at five. Stabilizers divisible by three and
nonordinarity are independent checks. The field discriminant $-3$ is
a separate exception. It must also be treated separately from $p=3$.

## 3. Arithmetic inputs behind the finite argument

* [Howard, Hypothesis 2.2.4 and Propositions 2.2.7–9](https://arxiv.org/pdf/1202.6353#page=5)
  use residual absolute irreducibility and Cartesian local conditions
  in a self-dual setting. They supply the paired shape and the local
  length calculation. Corollary 2.2.10 describes the residual change.
  [Hypothesis 2.3.1 and Lemma 2.3.3](https://arxiv.org/pdf/1202.6353#page=7)
  concern detection of nonzero classes and give the fresh cyclic
  readings. [Theorem 2.5.1](https://arxiv.org/pdf/1202.6353#page=13)
  uses a nontrivial free Euler system and both reciprocity laws.
* [Kim, §§4.1–4.2](https://arxiv.org/pdf/2203.12161#page=16)
  works at a good prime $p\ge5$, with absolute residual irreducibility
  over $K$. Assumption 4.21 adds absolute residual irreducibility over
  $\mathbb Q$ and residual ramification at each $r\mid N^-$ with
  $r\equiv\pm1\bmod p$. The [broader comparison in §2.1](https://arxiv.org/pdf/2203.12161#page=4)
  also assumes surjectivity, a Manin constant prime to $p$ and an odd
  field discriminant coprime to $Np$ and different from $-3$.
  [Theorem 4.24](https://arxiv.org/pdf/2203.12161#page=18)
  assumes freeness at all depths and a nonzero scalar system.
* [DefiniteInertia](../tau-track/TauTrack/Corners/InertTwists/DefiniteInertia.lean)
  exhibits inertia moving a $p$-torsion point at each original $N$ for
  every odd $p$. In [Sweeting's Lemma 4.6.5](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=40), the loss
  $C$ sums $v_\pi(r-1)$ over $r\mid N_2$ where the residual representation
  is unramified. For $N_2=N$ the sum is empty. Thus the bound
  $k-\nu(Q)C$ in [Theorem 4.6.7](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=41) retains full precision
  under that theorem's other hypotheses, including (TW) at three.
  This concerns the length of a Hecke congruence module. It does not
  supply the two [reciprocity laws](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=22).

## 4. The precise role of rank-zero BSD

[Kim, §4.2.3](https://arxiv.org/pdf/2203.12161#page=17) sums a
level-raised quaternionic form on the class-group orbit of a
conductor-one Gross point. At an even support $Q$ the discriminant is
$N^-\prod_{\ell\in Q}\ell$. One must identify the integral eigenform
and orbit, including any stabilizer factors, before comparing its
value to a ternary count. At odd supports one needs localized classes.

Sweeting's [Theorem 8.1.1](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=71) treats **nontriviality**.
For nonordinary $p$ it invokes [Hypothesis 8.5.4](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=80)
for both $f$ and $f\otimes\chi_K$. This is a rank-zero $p$-part
Tamagawa number formula for congruent weight-two eigenforms at
squarefree level increments, with the stipulated coefficient rings,
residual congruence and finite Selmer group. Proposition 8.5.2 records
the local corrections. The scope includes increment one. Applying this
as an input in a proof of BSD for the original twist risks circularity.

Theorem D identifies the least conductor support with a **nonzero**
classical scalar with the larger of two signed Selmer ranks. The
[workshop primitivity test](DEFINITE-TOWER.md#4-the-first-unit-and-its-search-depth)
instead needs a **unit** in the chosen integral system. A possible
sufficient arithmetic input is a rank-zero $p$-part formula at a
genuinely raised core, together with comparison of the periods, local
factors, Selmer structures and integral scalar there. Deducing a unit
from this package is a remaining step.
