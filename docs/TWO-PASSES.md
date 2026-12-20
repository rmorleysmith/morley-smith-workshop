# Two passes from a conductor pair to the square divisor

**Current lower bound.** [The fixed first law](FIRST-RECIPROCITY.md) gives the
local identities required of both pairs in `Model.signed_lower`. The
abstract comparisons below are consequences used in the proof.

[Conductor pairs](CONDUCTOR-PAIRS.md) · [Which inputs carry arithmetic?](ARITHMETIC-LAYERS.md) · [At three](DEFINITE-SOURCES.md) · [Secondary descent](SECONDARY-DESCENT.md) · [Ledger](STRUCTURES.md) §§1.349, 1.454–1.460, 1.466–1.468

**Why should a nonzero scalar give two factors of $p$?** A first pass
through a reciprocity square produces a nonzero Selmer class $d$.
Choose a new local reading $f$ with $f(d)\ne0$. A second pass produces a
nonzero Selmer class $c$ with $f(c)=0$. These classes are independent.
The second factor comes from the kernel of the reading that found the
first class.

This is a conditional lower bound. It uses actual global cohomology and
local conditions. The construction of the required arithmetic classes
is open. Here is how far one can get from the original Brandt lists.

## 1. The walks and the symmetry are now theorems

Work on the definite side over $K=\mathbb Q(\sqrt{-q})$ with inert
level $N$ and base curve $E$. Write $W=E^{-q}$ for the rational twist.
For $D=-q<-4$ the normalized root is $B=A/2$. Use distinct conductor
primes $\ell,r$ satisfying `PrimeAt`, including the required trace and
order congruences.

* [DerivedWalk](../tau-track/TauTrack/Corners/InertTwists/DerivedWalk.lean) constructs all single-prime fibres.
  A generator of $\mathbb F_{\ell^2}^\times$ has projective period
  $\ell+1$. The subtlety is using the same generator on **every**
  oriented CM ideal. Polarization of the scaled norm gives an element
  with invertible normalized norm. Its scaled adjugate transfers the
  matrix chart to the ideal even if $\ell$ divides the representative's
  norm. `pair_nonempty` combines two such walks.
* [DerivedWalkUnique](../tau-track/TauTrack/Corners/InertTwists/DerivedWalkUnique.lean) proves that any two
  allowed choices give associate derivatives. Exhaust the neighbours,
  locate two successive vertices of one walk on the other and take
  the difference of their indices. A determinant argument makes this
  step multiplier uniform across the fibres, and bijectivity makes it
  a unit. Origins may vary from fibre to fibre. `Pair.unit_iff`
  removes the choice from the unit test.
* [DerivedWalkReflect](../tau-track/TauTrack/Corners/InertTwists/DerivedWalkReflect.lean) proves a simultaneous
  symmetry of the **integral** table. Conjugation followed by the
  ramified Atkin–Lehner action sends the class $A_0$ to
  $C_W A_0^{-1}$. For suitable offsets $a,b$ depending on $A_0$,
  `Positive.central` gives

$$
f_{C_W A_0^{-1}}(a-i,b-j)=f_{A_0}(i,j).
$$

The action carries ideal intersections to ideal intersections. The
ramified Brandt row has degree one, and the four selected functions
are fixed (`positive17`, `positive73`, `positive89`, `positive113`).
After summing over classes, a singleton weight changes sign and its
offset vanishes by the Hecke relation. At odd $p$, `Positive.singles`
therefore kills both singleton scalars. In the product $ij$ the two
signs cancel. **Symmetry permits** a surviving mixed term. For $-139$
one tested pair vanishes and another survives.

## 2. Every origin, every prime

Compress an array of dimension $r$ by the residues of its coordinates
modulo $p$. Assume its sum along any axis, with all other coordinates
fixed, vanishes modulo $p$. Then every monomial missing an axis sums
to zero against it. Only the top multilinear term survives translation
of the coordinates.

[DerivedCube](../tau-track/TauTrack/Corners/InertTwists/DerivedCube.lean) proves `every_prime` in arbitrary
finite dimension. For $\Delta_i f(x)=f(x)-f(x+e_i)$, the mixed moment
is recovered at **any** origin by $\prod_i\Delta_i^{p-2}$ on the
compressed table. The reason is the short congruence

$$
(-1)^j\binom{p-2}{j}\equiv j+1\pmod p,\qquad 0\le j\le p-1.
$$

The last weight is zero. The offset disappears by the margins.
At three the weights are $(1,-1,0)$. At five they are
$(1,-3,3,-1,0)$. At seven use fifth differences. These are repeated
differences of **table coordinates**, distinct from the
[inverse Galois differences](SECONDARY-DESCENT.md#2-any-subset-of-directions-including-at-three)
on point coefficients. `Pair.difference` proves the two-axis statement
for the actual conductor derivative from both Hecke margins.
The higher-dimensional theorem needs an array with the stated margins.
It does not construct the higher conductor systems.

## 3. Obtaining a first test class

Write $H_v$ for the local Kummer condition on $H^1(K,E[p])$.
A relaxed class at $x$ is nonzero and lies in $H_v$ at every $v\ne x$.
[DefiniteRelax](../tau-track/TauTrack/Corners/InertTwists/DefiniteRelax.lean) gives two ways of obtaining one.

1. Use the free line of a supplied odd singleton at the same place.
   Take its subgroup killed by $p$ and pull it back to residual
   coefficients. `Realization.relaxed` allows different precisions.
2. Use a second unit pair with axes $u,v$ avoiding $x$. A `Seed`
   consists of four global classes with the indicated away conditions,
   comparisons on the four edges and a unit multiple of the scalar as
   top boundary. Take the first nonzero class in the order base, left,
   right, top. A zero predecessor closes its outgoing local condition.
   If all three lower classes vanish, the unit boundary ensures a
   nonzero top. This is `Seed.relaxed`.

The two pairs may share the other prime. Only the distinguished axis
$x$ of the first pair must be fresh for this construction. A unit scalar
does **not** manufacture the four classes. In particular the boundary
in `Seed` is supplied, and its value is specified only up to a unit.
The seed alone cannot identify a particular geometric reciprocity map.

## 4. Why a second pass works

Suppose $p\mid B$ is odd. The root and singleton scalars are zero
modulo $p$. Suppose the mixed scalar is a unit. The first input above
supplies $d_0$ relaxed at $x$. A detecting site $t$ reads $d_0$
nontrivially. The other input, `Responds`, supplies the
[reciprocity square](CONDUCTOR-PAIRS.md#3-how-a-unit-would-force-a-lower-bound)
at sufficiently large such sites.

If the three lower classes supplied no nonzero Selmer class, their
local conditions would force them to vanish in succession. Both top
edges would close. Reciprocity would set the product of the detecting
reading and the unit top boundary equal to zero. Hence one lower class
works. The extra conclusion of [Square.kernel](../tau-track/TauTrack/Corners/InertTwists/DefiniteDouble.lean)
is that the surviving class lies in the **kernel** of the local reading.

A Selmer class is relaxed at any chosen $x$. Use the first survivor
$d$ as the next input. Detection and the same response hypothesis give
a reading $f$ and a second survivor $c$ with

$$c\ne0,\qquad f(c)=0,\qquad f(d)\ne0.$$

Thus $\langle c\rangle$ has order $p$ and $d$ still has order $p$ in
the quotient. `Model.square_lower` uses geometric twist transport to give
$p^2\mid\#\operatorname{Sel}_p(W/\mathbb Q)$. The starting class may come
from either route in §3. [Pair.lower_of_second](../tau-track/TauTrack/Corners/InertTwists/DerivedSquarefree.lean)
combines the seed route with the four-family symmetry. It needs
neither an even-jump hypothesis nor a raised realization.

### Which reciprocity is proved?

There is a separate version using the actual local Tate pairings.
[DefiniteRelaxLocal](../tau-track/TauTrack/Corners/InertTwists/DefiniteRelaxLocal.lean) chooses a nonzero sign
component of the unramified localization of $d$. A singular response
of that sign pairs nontrivially with it. The proof uses global
reciprocity, Kummer isotropy and the transverse condition at $x$.
It does not require the reduced reciprocity sum as a field of the
response.

For the second pass, [Model.signed_lower_of_supply](../tau-track/TauTrack/Corners/InertTwists/DefiniteSignedLower.lean)
assumes `OppositeSupply`. Outside a finite exceptional set, both signs
must be available at the deep Kolyvagin places of depth one. The top
has a signed singular representative $v$ modulo Kummer. The three
lower classes are finite there and their localizations have the
opposite sign. The isometry of conjugation gives
$\langle\operatorname{loc}_t c,v\rangle
=-\langle\operatorname{loc}_t c,v\rangle$, so this is zero at odd $p$.
This proves the required kernel property using that pairing.

Producing the classes with those signs, comparisons, transverse
vanishing and boundary values from the Shimura-curve construction
remains open. The two-pass theorem is a sufficient criterion.
It does not assert that patched reciprocity automatically provides
these finite responses. See [the source concordance](DEFINITE-SOURCES.md),
especially for the nonordinary prime three at 17 and 73.

## 5. The squarefree case and the next calculation

If $|B|$ is squarefree, [FamilyData.squarefree_lower](../tau-track/TauTrack/Corners/InertTwists/DerivedSquarefree.lean)
combines the residual divisors at the primes of $B$ into

$$B^2\mid\#\operatorname{Sel}_{|B|}(W/\mathbb Q).$$

Indeed the family hypotheses identify each odd Selmer group with the
corresponding torsion subgroup of Ш. Each $p$-torsion subgroup embeds
in the $|B|$-torsion subgroup. With the **separate** odd-primary upper
tests, `FamilyData.squarefree_strong` gives $\#Ш=B^2$, strong BSD
and Tate matching for a supplied datum. This does not construct a
twisted Siegel witness. At $p^2\mid B$ the residual divisor covers
only the first two factors of $p$.

The [exact enumerator](../scripts/check-derived-pairs.py) gives these
two possible pairs for each level-17 case. The residues are in the
script's generator convention. The table orders the first pair so
its first prime is fresh. Transposing a table with the same generators
preserves the mixed sum by exchanging the two summation indices.

| $D$ | $p$ | First pair | Residue | Second pair | Residue | $h$ | $p\mid h$ |
|---:|---:|---:|---:|---:|---:|---:|:---:|
| −139 | 3 | 197, 179 | 2 | 179, 227 | 2 | 3 | yes |
| −167 | 3 | 53, 41 | 2 | 41, 59 | 1 | 11 | no |
| −199 | 3 | 59, 41 | 2 | 41, 137 | 2 | 9 | yes |
| −283 | 3 | 47, 359 | 2 | 53, 359 | 2 | 3 | yes |
| −227 | 5 | 199, 149 | 4 | 149, 499 | 1 | 5 | yes |

These are exact computations outside Lean. At $-167$, where $3$ does
not divide the class number, [the first calculation](FIRST-RECIPROCITY.md#5-first-calculation-at-level-17)
uses the pair $(41,59)$ at 53. The corresponding calculation
at $-139$ is to construct a response over 197 for the pair $(179,227)$
and verify its comparisons. That would supply a relaxed class for the
first pair. The detecting-site responses for that pair are a separate
requirement. Neither the table nor a choice of boundary homomorphism
alone proves the lower bound.
