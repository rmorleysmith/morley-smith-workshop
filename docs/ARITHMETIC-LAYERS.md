# Which definite systems carry arithmetic information?

[Conductor pairs](CONDUCTOR-PAIRS.md) · [STRUCTURES](STRUCTURES.md) §§1.114, 1.253, 1.316, 1.349, 1.372, 1.458–1.461

**Lower-bound update.** The [two-pass argument](TWO-PASSES.md) needs
only a relaxed class and responses at the detecting sites for a unit
pair with vanishing lower scalars. At squarefree Gross amplitude
the resulting residual divisors suffice for the full lower bound.
The response classes still need an arithmetic construction.

**Precision update.** [Model.definite_visible](../tau-track/TauTrack/Corners/InertTwists/DefinitePrecision.lean) needs only $k=m+1$ at $m=v_p(B)$ under realization and even root jumps. The earlier larger precision below remains sufficient.

[Finite tower](DEFINITE-TOWER.md) · [Source hypotheses](DEFINITE-SOURCES.md) · [Convex hulls](CONVEX-HULLS.md) · [Four families](PRIME-TWIST-FAMILIES.md)

Take one of the four curves of conductor $N=17,73,89,113$, a prime
$q\equiv3\bmod4$ with $N$ nonsquare modulo $q$, and $K=\mathbb Q(\sqrt{-q})$.
Write $W=E^{-q}$, $A$ for the signed ternary count, $B=A/2$, and
$p$ for the odd coefficient prime. At the root, **both changes of
coordinates are now theorems**. The quadratic Selmer group becomes
the rational twist group, and the normalized integral orbit sum becomes
$B$. Constructing a compatible system at raised levels is open.

## 1. A test of the old interface

The review of 629b8c0f suggested trying to manufacture the entire
abstract tower from its first group. The suggestion works. For
$B\ne0$, put $m=v_p(|B|)$ and $k=2m+1$. Then
[layer_nonempty_iff](../tau-track/TauTrack/Corners/InertTwists/BipartiteExistence.lean)
proves exactly

$$
\operatorname{Nonempty}(\mathrm{Layer}(W,A,p))
\iff
\exists c,\quad \operatorname{Sel}_{p^k}(W/\mathbb Q)\simeq
\mathrm{Paired}(p,c)\quad\text{and}\quad M=\sum_j c_j\le m .
$$

Here $c_j$ are the column heights of one copy of a finite group and
$\mathrm{Paired}$ takes two copies. The forward implication uses the
common defect. For the [converse](../tau-track/TauTrack/Corners/InertTwists/BipartiteModel.lean)
take sites in $\mathbb N$, subtract $\lceil |s|/2\rceil$ from each
column with truncation at zero, and use the common defect $m-M$.
Use the specified integer $B$ at the root. Odd cores themselves give
the residual witnesses. The off-site rule allows a missing site or
a deletion whose result is no longer a core. When $B=0$ even the bound
disappears at the old test precision.

This explains the risk of using existence of a Layer as a source of
upper bounds. Its content already includes the upper bound. The finite
theorem remains useful for a **specified** family of arithmetic objects.

## 2. What the convex hull measures at three

In the [simplex of Gross points](CONVEX-HULLS.md#2-gross-points-in-the-simplex)
use one orientation. Let $n_i$ count the classes landing at order $i$,
$w_i=\#O_i^\times/2$, $r_i$ the raw ternary count, and
$u=\#\mathcal O_K^\times/2$. The two orientations have equal sizes in
each fibre. Thus $m_i=2n_i$ in the hull note and the same probability
vector is $n_i/h_K$. [Orbit–stabilizer](../tau-track/TauTrack/Corners/InertTwists/ClassObstruction.lean)
gives $2w_i n_i=u r_i$. The hull note's function on the vertices is
$F_i=w_i\psi_i$ in the Lean convention, where $\psi_i$ multiplies
the raw counts. So the [positive period](../tau-track/TauTrack/Corners/InertTwists/GrossIntegral.lean)
satisfies

$$
P=\sum_i n_i F_i = \frac{u}{2}\sum_i r_i\psi_i=uB.
$$

In particular the hull's two-orientation pairing is $2P$.
At level 17 the two values are $3,-1$. If $x$ classes land on the
hexagon, then $P=4x-h_K$. Equilibrium is exactly $x=h_K/4$.

**One projection for all four levels.** [GrossSimplex](../tau-track/TauTrack/Corners/InertTwists/GrossSimplex.lean)
checks that every weight-three corner has value 3 and every other
corner has value $+1$ or $-1$. Count the three fibres by $x,y,z$
respectively. Lean proves

$$
x+y+z=h_K,\qquad 3x+y-z=uB.
$$

For $q\ne3$, $3\mid B$ precisely when $y\equiv z\bmod3$.
At level 73 the hexagonal fibre is empty. At levels 17, 89 and 113
its contribution drops out modulo three. Equilibrium in the whole
simplex is a stronger condition than this congruence.

At **$q=3$**, the quadratic order itself has $u=3$. For each inert
member 17, 89 and 113 the uncorrected period is 3 and $B=1$.
Testing divisibility of $B$ by 3 now requires the raw sum modulo 9.
In general $3x\equiv3y\bmod3^{k+1}$ iff $x\equiv y\bmod3^k$.
Do the division in the integers before reducing.

[The four integral eigenlines](../tau-track/TauTrack/Corners/InertTwists/GrossIntegralFamilies.lean)
also admit [finite certificates](../tau-track/TauTrack/Corners/InertTwists/GrossIntegralFinite.lean).
First divide representation counts by $2w_j$ exactly over the integers.
A left multiplier then gives four times a projection off the target
line. Four is invertible at every odd prime. A single coordinate fixes the
unit ambiguity for a primitive vector. We used $T_2$ at 17, 89 and 113,
and one row of $T_3$ with the other rows of $T_2$ at 73.
This certifies the original eigenlines. Raised forms need their own checks.

## 3. Why the twist carries every local condition

[SelmerTwist.ofRoot](../tau-track/TauTrack/Corners/InertTwists/GeometricExplicit.lean)
uses $W=E.\mathrm{quadraticTwistOf}(t,n)$ with
$t^2-4n=-q$. Choose $a\in K$ with $a^2=-q$. Complex conjugation
exchanges the two roots. The isomorphism on points is compatible
with embeddings into the local closures. It carries the map from
torsion cohomology to point cohomology through each restriction square,
so its inverse preserves the kernels as well. This works at every
modulus. [A second construction](../tau-track/TauTrack/Corners/InertTwists/GeometricSelmer.lean)
accepts a degree-one morphism with the required conjugation sign.

The four rational base curves have trivial odd Selmer groups. The trace
of a quadratic Selmer class therefore vanishes at odd prime powers, and
conjugation acts by $-1$. The twist contributes a second minus sign.
[Model.transport](../tau-track/TauTrack/Corners/InertTwists/DefiniteBridge.lean)
applies quadratic descent to get equality of the finite group sizes
over $K$ and $\mathbb Q$ without a trace-index comparison.

## 4. What an arithmetic realization must supply

* [Sites and groups](../tau-track/TauTrack/Corners/InertTwists/DefinitePlaces.lean)
  use distinct inert rational primes with one selected sign, an actual
  place over each and a signed Frobenius basis. At a selected place
  project onto the $\epsilon$-line and require this projection to
  vanish in cohomology. Everywhere else keep the Kummer condition.
  The empty intersection of modifications recovers the original group.
  The columns are the integer halves of the jumps in the lengths of
  successive torsion subgroups.
* [Raised orders and periods](../tau-track/TauTrack/Corners/InertTwists/DefiniteBrandt.lean)
  use discriminant $N\prod_{\ell\in s}\ell$ on nonempty even supports.
  The old class list implies its level is prime. The new data specify
  ramification, maximal orders, ideal representatives, the norm lattices
  of their products and an optimal embedding with its ideal class action.
  A primitive integral lift satisfies the good Hecke congruences and
  chosen signs at the added primes. Its class sum must be divisible
  by $u$. At $p=q=3$ we ask for one extra digit in the congruences.
* [Realization](../tau-track/TauTrack/Corners/InertTwists/DefiniteSystem.lean)
  requires those normalized sums on even supports and a class on a
  free cyclic line in the actual modified group on odd supports. The
  order of its localization at the flipped prime must equal the order
  of the neighboring scalar. The finite interlacing, detection, residual
  exchange and reciprocity hypotheses remain required. This specifies
  the arithmetic data and tests them. It supplies no level-raising
  theorem or geometric construction of the odd classes.

[Model.asLayer](../tau-track/TauTrack/Corners/InertTwists/DefinitePair.lean)
recovers the old interface given a paired isomorphism. For the direct
count we only require that the jumps at the root be even. Indeed
[their sum telescopes](../tau-track/TauTrack/Corners/InertTwists/DefiniteCount.lean)
to the length of that group. Thus under the family hypotheses,
realization at $p$ and root parity,

$$
\#\operatorname{Sel}_{p^k}(W/\mathbb Q)\,p^{2\delta}=p^{2m}.
$$

[Model.definite and Model.matches_iff](../tau-track/TauTrack/Corners/InertTwists/DefiniteBridge.lean)
use this input at every odd prime. They give finiteness and the upper
bound on Ш. Strong BSD, or matching a supplied Siegel datum, is then
equivalent to a unit at a genuinely raised support of size $2m$ at
each $p\mid B$. This bounds the number of factors, with no bound on
the primes themselves. The [Siegel construction](DEFINITE-TOWER.md#6-return-to-the-four-families)
is still separate.

## 5. The first tests and the rank ladder

When $|B|=p$, [prime_pair](../tau-track/TauTrack/Corners/InertTwists/DefinitePair.lean)
needs the system and parity only at $p$. A unit on two added primes
and trivial residual Selmer groups at the other odd primes are together
equivalent to strong BSD.

| $(N,D)$ | $B$ | Test modulus | Base trace $a_p$ | Predicted order |
|---|---:|---:|---:|---:|
| $(73,-31)$ | $-3$ | 27 | 0 | 9 |
| $(89,-23)$ | $-3$ | 27 | 2 | 9 |
| $(17,-227)$ | $-5$ | 125 | $-2$ | 25 |

The [last example](../tau-track/TauTrack/Corners/InertTwists/GrossIntegralExamples.lean)
has exact raw counts $(0,10)$. The predicted orders in this table
remain to be proved as actual orders. See the [hypothesis map](DEFINITE-SOURCES.md)
for the ordinary and nonordinary split and the rank-zero $p$-part
of BSD at a genuinely raised core.

For a vanishing root use an independent positive precision $k$.
[BipartiteRank](../tau-track/TauTrack/Corners/InertTwists/BipartiteRank.lean)
measures the common depth $\delta$ at an even core. If the supplied
columns are $r+c_j$, representing $2r$ free directions and a paired
finite part with half-length $M$, then $\delta+M<k$ forces the
first nonzero even scalar at size $2r$. The next minima are
$\delta+\sum_j\max(c_j-a,0)$ at sizes $2r+2a$. This is a finite
profile theorem. Identifying the full rows with arithmetic rank needs
control as the precision grows. A very long torsion factor can look
free at a single precision.
