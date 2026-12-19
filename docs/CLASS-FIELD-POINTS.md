# Class-field points and the lower bound for Ш

19 December 2026 · [Theta module and mass](THETA-MODULE.md) · [Cubic pairing](CYCLIC-PAIRING.md) · [Structures](STRUCTURES.md) §§1.477–1.482 · [Point tables](CLASS-FIELD-TABLES.md) · [Four families](PRIME-TWIST-FAMILIES.md)

At level 17 and discriminant −643 the Gross vector is constant, with value −3 on
three classes. The predicted order of Ш is 81. How many of those
classes can the Hilbert class field explain? **Exactly nine.** Two
independent cubic points give the lower bound. A certified calculation
in a different field, of degree eight, gives the upper bound at the
first 3-Selmer layer. The [pairing calculation](CYCLIC-PAIRING.md)
now shows that these classes lift to order nine. The resulting
subgroup has order 81. An upper bound on the full group remains open.

**Scope.** Exact points give a lower bound by the predicted source
divisor in 38/38 nonempty rows. In 37/38 the two predicted numbers
agree. Neither count proves equality for Ш. Among the 87 rows with
$B^2>1$, the predicted Hilbert source covers the full target in 37,
half the 3-adic valuation at −643, and none in 49. In 46 of those
49 the target prime does not divide the class number.

There are two lattices here. The first is the free module on quaternionic
ideal classes. Projecting the CM orbit onto its primitive eigenline gives
the integer $B$. The second lattice is the group of points over the
class field modulo torsion. It gives actual locally trivial cocycles.
The general construction of enough points in the second lattice from
the first is open. In the examples below the points were found by search.
[Character kernels](CHARACTER-KERNELS.md) records what the first lattice
predicts about the second, including all 50 discrepancies with the
full target among 200 rows.

## 1. What the characters measure

Let $K=\mathbb Q(\sqrt{-q})$, with $q>3$ prime, $q\equiv3\bmod4$ and
$N$ inert. Write $H$ for its Hilbert class field, $G=\mathrm{Gal}(H/K)$,
$E$ for the base curve and $W=E^{-q}$. Write $f_i=w_i\psi_i$ for the
integral function on the corners. The group ring element is

$$
\theta=\sum_{A\in G} f(x_A)[A],\qquad B=\mathrm{aug}(\theta).
$$

At 17 the tables take $f=(-3,1)$, opposite to the orientation of
[GrossSimplex](../tau-track/TauTrack/Corners/InertTwists/GrossSimplex.lean). Thus $B=h-4x$, where $x$ counts
classes on the hexagonal corner. The predicted order is independent
of this sign. The unit correction at −3 is separate.

**(a) The period.** In the notation of Gross, *Heights and the special
values of L-series* (1987), the pairing on the classes has diagonal
entries $w_i$. For the character statement we use
[Cai, Shu and Tian, Theorem 1.2, pp. 2–3](https://arxiv.org/pdf/1408.1733#page=3).
Pairing their character sum with $\sum_i(f_i/w_i)[i]$ gives
$\chi^{-1}(\theta)$. Its squared projection length is
$|\chi(\theta)|^2/\sum_i f_i^2/w_i$. The remaining factor in the
central value is positive. At level 17 every nontrivial character
therefore sees just $-4\sum_{x_A\ \mathrm{hexagonal}}\chi(A)$.
Either constant orbit kills all these characters.

**(b) Parity.** The set of nonsplit places in the sign criterion of
[the same theorem](https://arxiv.org/pdf/1408.1733#page=2) is
$\{N,\infty\}$. This gives sign $+1$, also for the primitive conductor
characters in §6 with conductor prime to $N$. A zero here has even
order at least two. No algebraic rank follows from this parity alone.

The character calculation takes place in a definite quaternion algebra.
The [earlier trace construction](NONVANISHING-TWISTS.md) uses a different,
split auxiliary field. The symbol $K$ here always denotes the twisting
field.

## 2. Where the group comes from

**(c) The point lattice.** Suppose first that $G=C_p$, $p$ odd.
The [base certificates](../tau-track/TauTrack/Corners/InertTwists/BipartiteDescent.lean) and
[twist ranks](../tau-track/TauTrack/Corners/InertTwists/PrimeTwistBSD.lean) give rank zero over $K$ by
quadratic splitting. Assume $E(H)[p]=0$. For $T=E(H)_{\rm tors}$,
positive cohomology of $T$ vanishes by coprimality. We can use
$M=E(H)/T$, or equivalently $dE(H)$ with $d$ killing $T$ and
$d\equiv1\bmod p$. A fixed vector would be torsion, so the norm is zero.
For a generator $s$ the [cyclic resolution](https://kskedlaya.org/cft/sec_cohom-cyclic.html)
now gives

$$
H^1(G,E(H))\simeq M/(1-s)M,\qquad
\#H^1=p^r,\qquad (p-1)r=\operatorname{rank}_{\mathbb Z}M .
$$

The quotient is killed by $p$ since the norm acts on it by $p$.
To see the index, each $1-s^i$ for $1\le i<p$ gives the same image.
Their product is $p$ on $M$ by the primitive-root product formula.
Taking determinants proves the asserted power, without requiring a
global free basis over $\mathbb Z[\zeta_p]$. For $p=3$ the completion
is free over the discrete valuation ring $\mathbb Z_3[\omega]$.

If $F=H^{\langle c\rangle}$ for complex conjugation $c$, then
$\operatorname{rank} E(H)=2\operatorname{rank} E(F)$. Indeed $csc=s^{-1}$
and $s-s^{-1}$ exchanges the two eigenspaces of $c$ over $\mathbb Q$.
Its kernel is zero because $s$ has odd order and no fixed vectors.
This gives $r=2\operatorname{rank}E(F)/(p-1)$. In particular two
independent cubic points or four independent quintic points suffice
for a square of the corresponding prime.

For $C_9$ the rational representation can contain copies of
$\mathbb Q(\zeta_3)$ and $\mathbb Q(\zeta_9)$ with multiplicities $u,v$.
The same argument gives rank $u+3v$ over $F$ and index $3^{u+v}$
since $\Phi_3(1)=\Phi_9(1)=3$. This computes an order. Integral gluing
can affect the exponent. Rank at least six forces $u+v\ge2$.
At −419 the cubic subfield already gives a subgroup of order at least
nine by inflation.

**(d) Inflation and local triviality.** Inflation identifies this
cohomology with the kernel of restriction to $H$ in $H^1(K,E)$
([Milne, Class Field Theory, Ch. II](https://www.jmilne.org/math/CourseNotes/CFT.pdf)).
On geometric points a representative with value $P$ at $s$ takes the
value $\sum_{j<i}s^jP$ at $s^i$. If this is a coboundary, its
trivializing point is fixed by the kernel of the character, hence
belongs to $E(H)$. This explains why saturation matters.

At a finite place the unramified classes form a group of order the
local Tamagawa number. In particular they vanish at good reduction,
including places over $p$
([Biswas, Theorem 2.2 and Remark 2.3](https://arxiv.org/pdf/1311.6833#page=6)).
At the bad level prime we use splitting instead. The inert ideal $(N)$
is principal, so its Artin symbol in the Hilbert class field is trivial.
The ramified prime over $q$ is also principal, generated by $\sqrt{-q}$,
and has good reduction for $E$. The infinite place is complex. This
puts the entire source in $\mathrm{Ш}(E/K)$.

**(e) Removing the rational summand.** Restriction and corestriction
compose to multiplication by two, and in the other direction to
$1+c$. On odd-primary cohomology the invariant classes therefore
descend, including locally, by half-corestriction. The quadratic
isomorphism reverses the sign and identifies the other summand with
the invariant classes for $W$. Thus

$$
\mathrm{Ш}(E/K)[p^\infty]\simeq
\mathrm{Ш}(E/\mathbb Q)[p^\infty]\oplus\mathrm{Ш}(W/\mathbb Q)[p^\infty].
$$

This is the restriction–corestriction argument above applied also to
each completion, with the twist action as in
[Qiu, §1](https://arxiv.org/pdf/1003.4393). It requires no order formula
for Ш. The rational summand is zero for all four base models.
For 17a1 the exact citation is [StrongBSDCurves.sha_E17Q_eq_bot](../tau-track/TauTrack/BSDBridge/StrongBSDCurves.lean),
§1.288. Section 1.286 supplies the rank and 2-descent at 17, and its
explicit 3-isogeny calculation is for **19a1**. Section 1.293 concerns
the isogeny classes.

## 3. Two checkable witnesses at −139

Put $a^3-8a-9=0$. The first and third points in the
[certificate file](class-field-data/points.jsonl) are

$$
P=(3a^2-5,-13a^2-9a+15),\quad Q=(-a^2+3a+5,-4a^2+4a+21).
$$

For the ordinary independence check, at $(19,a-5)$ and $(41,a-25)$
the reduced groups have orders 24 and 48. Multiplying by 8 and 16
respectively and choosing the image of $P$ as generator gives rows
$(1,1),(1,0)$ on $(P,Q)$ over $\mathbb F_3$. At $(23,a-4)$ the order
is 20, so there is no rational 3-torsion over $F$. This proves
independence by reduction of a primitive integral relation.

A **second check** works on the actual quotient $M/(1-s)M$.
The order-three operator obeys $1+s+s^2=0$, hence
$(1-s)^2=-3s$. Every mod-three reading $L$ of $M$ gives a well-defined
reading $L(1-s)$ of the quotient. Choose the split reductions below.
The cyclic order on the three roots can be chosen at each place by
choosing the lift to the splitting field.

| Prime | Roots in order | Multiplier | Generator | P readings | Q readings |
|---|---|---|---|---|---|
| 41 | 20, 25, 37 | 16 | (12,28) | 1,1,1 | 1,0,2 |
| 283 | 158, 181, 227 | 100 | (146,203) | 1,2,0 | 1,2,0 |

Taking the first minus the second entries gives $(0,1)$ and
$(-1,-1)$. The images of the two points therefore span a quotient of order
nine on the source side, even without an upper rank calculation.
The [script](../scripts/numerics/rank_ladder/capitulation.py) verifies these finite reductions.
The [Lean instance](../tau-track/TauTrack/Corners/InertTwists/Class139.lean) proves the four point equations
and counts the two ternary shells as $(0,6)$, so the workshop amplitude
is $-6$. It still takes the field, torsion, local and residue data as
inputs. Its two maps must give the displayed values on the actual
points and their conjugates after clearing torsion.

The numerical cross-check gives heights 4.631303, 3.968126, 2.116359,
2.183356 and determinant 4.593276 for the indicated pair. Direct PARI
evaluation gives $L''(E/F,1)\simeq5.120706$ with value and first
derivative of order $10^{-39}$. The −23 control gives $L(E/F,1)\simeq
1.370316$ and only $x=7,11/4$ in the original box. These decimals
play no part in the certificates.

### What remains to instantiate in Lean

[At139.lower_of_cover](../tau-track/TauTrack/Corners/InertTwists/Class139.lean) is conditional. Its other
arguments also fix the quadratic field, the root, embeddings and
conjugation. The three substantial tasks are as follows.

* **Cover.** Construct the continuous cubic character from the sextic
  splitting field over $K$, lift a generator, prove its kernel fixes
  $a$, prove the base points torsion and produce a common torsion
  annihilator congruent to 1 modulo 3 upstairs. This needs field
  descent and torsion control, a substantial separate formalization.
* **Places.** Prove splitting at 17 and good integral reduction with
  inertia in the kernel elsewhere. The discriminant and local field
  comparison are the main costs. [ClassLocal](../tau-track/TauTrack/Corners/InertTwists/ClassLocal.lean)
  already turns those statements into local triviality.
* **Reductions.** Construct both additive maps on the actual lattice
  with compatible primes and generator, identify the residue models
  at 41 and 283 and check all eight readings after torsion clearing.
  The finite arithmetic is short. Relating reduction of geometric
  points to those explicit residue maps is a separate task.

For the upper bound I searched TauTrack for `E17Q` with 139, 643,
`1 35` and `1 161`, `upper_of_deep` and `Class139`, and inspected
`Corners/ShaAmplitude/Package1719`, [OddBSD](../tau-track/TauTrack/Corners/InertTwists/OddBSD.lean),
[PrimaryTest](../tau-track/TauTrack/Corners/InertTwists/PrimaryTest.lean), [DeepBounds](../tau-track/TauTrack/Corners/InertTwists/DeepBounds.lean)
and [CompleteTower](../tau-track/TauTrack/Corners/InertTwists/CompleteTower.lean). I found no instantiation
of `FamilyData.upper`'s `hb` at either twist. It requests all odd
primes, including those away from $B$. Its default test order at
three is 27 at −139 and 243 at −643. `DeepInput.bound` still needs
the auxiliary system, bad-place conditions and the appropriate
nondivisibility of its trace. The last comparison with $B$ remains
a substantial arithmetic task independent of the three lower-bound
inputs above. The external first-layer descent at −643 alone cannot
supply this upper bound.

## 4. Why −643 separates the predictions

Here $F=\mathbb Q[a]/(a^3-2a-5)$ and $\theta=-3(1+s+s^2)$.
Two points are $(a+3,-2a^2-a-2)$ and
$(a^2+a+3,-4a^2-4a-7)$. The reduction rows over 11 and 19 on
these points form the identity matrix modulo 3. The reduction over
5 has order 8. Section 2 gives at least nine elements of
$\mathrm{Ш}(W)[3]$.

For the reverse inequality use [Schaefer and Stoll, Propositions 4.6
and 6.4, §§5–7](https://www.mathe2.uni-bayreuth.de/stoll/papers/p-descent-long.pdf).
More precisely, [Proposition 6.4 and Corollary 7.1](https://www.mathe2.uni-bayreuth.de/stoll/papers/p-descent-long.pdf#page=12)
apply to a prime $p$, a Galois-stable spanning subset
$X\subset E[p]\setminus\{0\}$ and $G=\mathrm{Gal}(K(E[p])/K)$.
The sufficient condition is $p\nmid |G|$ **or** $p\nmid |X|$.
Section 5(i) requires Weil evaluation on first cohomology to be
“injective both globally and locally”. The target after Kummer
identification is the multiplicative group of the étale algebra
of $X$ modulo $p$-th powers. Proposition 4.6 controls ramification
using places over $p$ and those with Tamagawa factor divisible by
$p$ on either side of the isogeny. Here their base is $\mathbb Q$,
the curve is $W$ and the isogeny is multiplication by three.
Take the whole Galois set of eight nonzero 3-torsion points. It spans,
and three does not divide eight, so Weil-pairing evaluation injects
the Selmer group into the point field modulo cubes, unramified outside
the allowed primes. The local Tamagawa numbers of $W$ at 17 and 643
are both 2. Only 3 is needed in the set of primes.

Let $z$ be the $x$-coordinate on the untwisted model, satisfying
$3z^4-3z^3-3z^2-165z+41=0$. Put $L=\mathbb Q(z)$ and

$$
J=L\left(\sqrt{-643(4z^3-3z^2-2z-55)}\right).
$$

The square root is the twisted ordinate in completed-square
coordinates. The [octic certificate](../scripts/numerics/rank_ladder/octic_643.py) verifies the
irreducible resultant of degree eight, signatures $(2,1)$ and $(2,3)$,
one totally ramified prime above three, roots of unity $\{\pm1\}$ in
$J$, and class group $C_2$ using [PARI's bnfcertify](https://pari.math.u-bordeaux.fr/pub/pari/manuals/2.17.2/refcard-nf.pdf).

Negating the torsion point inverts the pairing. Every image is
anti-invariant under $J/L$. Its valuation at the unique prime over
three is therefore its own negative modulo three. All valuations are
multiples of three. Since the class group has no 3-torsion, dividing
out a cube leaves a global unit. The unit dimension modulo cubes is
four, with invariant dimension two by the norm and inclusion from
$L$ (their composite is squaring). The anti-invariant dimension is two.
Hence the 3-Selmer dimension is **exactly two**. The twist has rank
zero and no rational 3-torsion.

It follows that $\operatorname{rank}E(F)=2$ exactly and the class-field
source has order nine. The shape $(\mathbb Z/3)^4$ is excluded.
[The Cassels–Tate pairing](https://klein.mit.edu/~poonen/papers/sha.pdf)
is alternating and perfect on the finite group, so the 3-primary
part consists of one pair of equal cyclic factors. The [cyclic pairing](CYCLIC-PAIRING.md)
now gives exponent **at least nine**. To prove equality at three
it remains to exclude order 27. These deductions use external classical results and
exact PARI computations, with no conductor-moment or ordinarity assumption.

## 5. Which lattice quotient?

[CornerIndex](../tau-track/TauTrack/Corners/InertTwists/LatticeShape.lean) is the primitive line modulo
the projected class, $\mathbb Z/B\mathbb Z$. The proposed group
isomorphism to two copies implies strong BSD by
[FamilyData.strong_iff_card](../tau-track/TauTrack/Corners/InertTwists/OddBSD.lean). The isomorphism
is a stronger prediction than the order conjecture.
The cyclic guess can fail in principle if there are more than two
independent classes at a prime.

There is already a sharp warning about a different guess. For a
constant vector $c$, multiplication by $\theta$ on $\mathbb Z[G]$
has an all-$c$ matrix. Subtract the first row and column from the
others to get Smith diagonal $(|c|,0,\dots,0)$. Its torsion has order
$|c|$, missing the factor $h$ in $|B|$. At −139 this torsion vanishes,
while the point lattice gives at least nine classes. At −643 the
source measures only the first layer. Neither calculation constructs
the missing map from quaternionic classes to points.

## 6. Ramification and what to try next

The [conductor experiment](CLASS-FIELD-TABLES.md#the-ramified-control)
finds two exactly equal projections at −167. Here $3\nmid h=11$, so
the unramified Hilbert class field cannot contribute 3-classes.
At 149 every class from the cyclic cubic extension passes the local
test. At 59 a genuine obstruction remains possible. Finding points
at 149 would isolate the point-construction issue from that local
question. At −643 the two order-nine lifts account for the extra
factor in the lower bound.

The parallel with the [principal ideal theorem](https://www.jmilne.org/math/CourseNotes/CFT310.pdf#page=134)
is that the classes die after extension. Via restriction of scalars this
is an instance of [visibility in the sense of Cremona and Mazur](https://www.tandfonline.com/doi/abs/10.1080/10586458.2000.10504633).
The [Mazur–Tate and anticyclotomic setting](https://math.mcgill.ca/darmon/pub/Articles/Tributes/4.Tate/tate.pdf)
explains why retaining the group variable matters. Kolyvagin's conductor
classes likewise require local checks at added primes. The partial-sum
cocycle here starts from a norm-zero point, and an equality between it
and a Kolyvagin class would need a separate comparison.

## 7. Where the proofs live

* [CyclicIndex](../tau-track/TauTrack/Corners/InertTwists/CyclicIndex.lean) and [CyclicHOne](../tau-track/TauTrack/Corners/InertTwists/CyclicHOne.lean)
  prove the elementary abelian structure for a finite free integral
  module in Mathlib group cohomology. Finitely generated torsion-free
  abelian groups admit this structure.
* [ClassLattice](../tau-track/TauTrack/Corners/InertTwists/ClassLattice.lean) constructs the lattice $dE(H)$
  in geometric points from the character and torsion data.
  [ClassInflation](../tau-track/TauTrack/Corners/InertTwists/ClassInflation.lean) proves the exact kernel
  and injectivity of the induced map into continuous cohomology.
* [ClassLocal](../tau-track/TauTrack/Corners/InertTwists/ClassLocal.lean) gives the embedding in the
  quadratic Ш layer. On the rational side it proves divisibility
  via the Selmer surjection, [quadratic descent](../tau-track/TauTrack/Corners/InertTwists/BipartiteDescent.lean)
  and [geometric twisting](../tau-track/TauTrack/Corners/InertTwists/GeometricExplicit.lean).
  [ClassThree](../tau-track/TauTrack/Corners/InertTwists/ClassThree.lean) proves the two-line test.
  [At139.lower_of_cover](../tau-track/TauTrack/Corners/InertTwists/Class139.lean) specializes it. The
  arithmetic inputs in §3 are still hypotheses of that theorem.

The prior-work check began with Octo queries for inflation–restriction
in first Galois cohomology, unramified good reduction and quadratic
Selmer decomposition. Octo returned Mathlib's `H1InfRes` and its
monomorphism. Searches across TauTrack and TauCeti for `inflation`,
`H1pi`, `unramified` with `goodReduction`, `pointRes`, `selmerShaMap`,
`fixed_selmer_lift` and `SelmerTwist` found the continuous cohomology
and Kummer machinery, [the good-reduction proof](../tau-track/TauTrack/Unramified/Cohomology.lean)
and its [local application](../tau-track/TauTrack/Kolyvagin/UnramifiedGood.lean).
The latter supplies the restriction argument adapted here.
Searching `capitul*` and `visib*` in ARITHMETIC-LAYERS, DEFINITE-TOWER,
DEFORMED-NORM and DERIVATIVE-* found the precision usage in
[Definite tower](DEFINITE-TOWER.md). The related
[ray transfer](RAY-TRANSFER.md) detects classes by localization.
Here visibility refers to the kernel of restriction to a field.
The [previous reciprocity review](FIRST-RECIPROCITY.md) remains separate.
