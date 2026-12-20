# From a maximizing pair to a maximizing triple

**Every maximizing pair extends to a maximizing triple.** The new prime
can avoid any prescribed finite set. The proof applies at every exact
trace depth, including when the first two peaks differ or when the
third peak is below the ceiling.

Use the [four-family hypotheses](QUADRATIC-LOWER.md#1-the-sharp-count).
Fix a complete eligible source over $K$ for a twist $W$ at level 17,
73, 89 or 113, and an odd prime $p$. The source point is divisible by
$p^m$ over $K$ and indivisible by $p^{m+1}$. Use its doubled system
at modulus $p^{m+1}$. Let $L_i$ be localization at the auxiliary prime
$i$. Write

$$
a(s)=\log_p\operatorname{ord}(\kappa_s),\qquad
P_n=\max_{|s|\le n}a(s),\qquad
(d,e,g)=(P_1-1,P_2-P_1,P_3-P_2).
$$

A maximizing pair $t$ has $a(t)=P_2$. The groups $S^+$ and $S^-$
are the two signs of the Selmer group over $K$ at this modulus.
Write $J_s^\pm$ for the subgroups vanishing at every site of $s$.
Let $c_j$ be the descending invariant exponents of $S^+$, indexed
from zero and padded by zeros.

[What the peaks measure](#1-what-the-peaks-measure) ·
[The even bound](#2-how-the-trace-controls-an-even-support) ·
[The common parent](#3-choosing-a-common-parent) ·
[Two coordinates](#4-why-two-coordinates-suffice) ·
[The rational count](#5-two-pairs-and-the-rational-count) ·
[The next step](#6-what-remains-for-bsd)

## 1. What the peaks measure

[ReadySource.triple_order](../tau-track/TauTrack/Corners/InertTwists/TripleExchange.lean) and
[ReadySource.third_factor](../tau-track/TauTrack/Corners/InertTwists/ThirdFactor.lean) prove, for every maximizing
pair $t$ and finite exclusion set $F$,

$$
\boxed{\max_{r\notin t\cup F}a(t+r)=P_3=P_2+\log_p\exp J_t^+=P_2+c_2.}
$$

Here $t+r$ means adjoining one new prime. Every maximizing pair thus
minimizes the exponent of the strict positive group among all pairs.
The [previous step](PAIR-EXCHANGE.md) identified $e$ with the
negative strict exponent in logarithmic units at any maximizing
singleton. This time the positive direction supplies **two pairs**.

$$
\boxed{(c_0,c_1,c_2,c_3)=(d,d,g,g).}
$$

This is [ReadySource.four_positive_factors](../tau-track/TauTrack/Corners/InertTwists/FourFactors.lean). The
difference between the two signs is visible in the counts. Put
$X_m=\#\text{Ш}(W/K)[p^{m+1}]$ and
$R=\#\text{Ш}(W/\mathbb Q)[p^\infty]$. Then

$$
p^{2(d+e+g)}\mid X_m\mid p^{2m},
\qquad p^{2(d+g)}\mid R.
$$

The first divisor follows from [three adjacent steps](../tau-track/TauTrack/Corners/InertTwists/TripleExchange.lean)
and the [signed count](QUADRATIC-LOWER.md#2-why-each-gain-enters-twice).
The [second divisor](../tau-track/TauTrack/Corners/InertTwists/TripleCount.lean) comes with an exact description
of the remaining factor in [§5](#5-two-pairs-and-the-rational-count).
No initial equality $P_2=P_1$ is needed.

## 2. How the trace controls an even support

The useful input is a bound on derivatives at the **sites of the
given support**. For any nonempty even support $s$ and $H\ge1$,
suppose

$$
\log_p\operatorname{ord}(L_j\kappa_v)\le H
\quad(j\in s,\ |v|=|s|-1).
$$

Then [ReadySource.even_site_bound](../tau-track/TauTrack/Corners/InertTwists/EvenSiteBound.lean) proves

$$
a(s)\le H+e.
$$

The smaller supports $v$ can contain primes outside $s$. This matters
when exchanging primes. The bound applies even to a pair far below
the global maximum.

To prove it, suppose $a(s)>H+e$. The [edge law](../tau-track/TauTrack/Corners/InertTwists/EdgeOrder.lean) bounds
the order of every reading of $\kappa_s$ on $s$ by $p^H$.
After scaling by $p^H$ we have a negative Selmer class. At a
maximizing singleton the divided trace $z$ has full local order.
Subtract a multiple of $z$ there. What remains is killed by $p^e$,
by [the negative exponent formula](../tau-track/TauTrack/Corners/InertTwists/PairOrder.lean). Hence the last
nonzero multiple of $\kappa_s$ lies on the line of the bottom class
$\kappa_\varnothing=p^m z$.

All sites of $s$ are therefore silent on the bottom. Every prime
detecting the bottom sees the full order of $\kappa_s$.
[Detector exchange](../tau-track/TauTrack/Corners/InertTwists/DetectorExchange.lean) replaces one old prime
by a detector $r$ without lowering the order. Call the resulting
support $w$.

On the retained sites the same $H$ bound still holds. Thus
$p^H\kappa_w$ satisfies the Selmer conditions away from $r$. If it
were singular at $r$, it would pair nontrivially there with $z$,
which has full order at $r$. There is no other term to balance it.
By reciprocity and the edge law the reading at $r$ is zero after
scaling. Now all sites of $w$ satisfy the bound. The same argument
with the bottom line forces $r$ to see the full order, a contradiction.
See [last_detector and negative_detected](../tau-track/TauTrack/Corners/InertTwists/NegativeDetector.lean).

## 3. Choosing a common parent

Suppose $g>0$. Put $B=P_3$. Among **all pairs inside all maximizing
triples**, choose a pair $s$ of largest exponent $A$. There is a small
technical point about $A=0$. The formal proof first allows the empty
support as well, so the maximum is at least one. The
[reciprocity argument](../tau-track/TauTrack/Corners/InertTwists/InsideRise.lean) then forces this parent to be a
single deletion, hence a pair.

Starting with $s+i$ it produces another maximizing triple $s+r$.
Their readings across the two new sites both have order $p^B$.
Every reading on each triple's own sites has order at most $p^A$,
since deleting one prime gives a pair in a maximizing triple.
Choosing $s$ across the entire level is what makes this bound true
for the **second** triple too. See [odd_parents](../tau-track/TauTrack/Corners/InertTwists/OddParents.lean).

Put $q'=B-A$ and form the positive Selmer classes
$x=p^A\kappa_{s+i}$ and $y=p^A\kappa_{s+r}$. Their local order
exponents are

| Class | At $i$ | At $r$ | At either site of $s$ |
|---|---:|---:|---:|
| $x$ | 0 | $q'$ | 0 |
| $y$ | $q'$ | 0 | 0 |

Thus $q'\ge g$. Also $q'\le d$, since $p^d$ kills $S^+$ by the
[singleton calculation](SILENT-DERIVATIVES.md#1-the-rational-exponent).

## 4. Why two coordinates suffice

Take **any** pair $t$. Suppose $p^h$ kills $J_t^+$ with $h<g$.
The two localization maps on $S^+$ at $t$ have cyclic images.
For any three elements, one of them is an integral combination of
the other two modulo $J_t^+$. Indeed, use a reading of largest order
to clear the first coordinate on the other two elements. In the
second coordinate one of those two remaining readings generates the
other. This [elimination](../tau-track/TauTrack/Corners/InertTwists/TwoCoordinates.lean) works over a prime-power
ring, including when neither initial entry is a unit.

For $z'\in S^+$, the class $p^{d-q'}z'$ is killed by $p^{q'}$.
Subtract multiples of $x,y$ to clear its readings at $r,i$, using
the table above. Call the result $v$. Apply elimination at $t$ to
$x,y,v$. The element expressed by the other two cannot be $x$ or $y$.
Its private reading at $r$ or $i$ would have order $p^{q'}$ but be
killed by $p^h$. It follows that $v$ is the combination modulo the
kernel. At $j\in s$ both corrections vanish, giving

$$
p^{d-q'+h} L_j z'=0.
$$

See [third_reading](../tau-track/TauTrack/Corners/InertTwists/ThirdReading.lean) and [odd_readings](../tau-track/TauTrack/Corners/InertTwists/OddReadings.lean).
In particular take $z'=p\kappa_{\{\ell\}}$ for every singleton
$\ell$. Section 2 applies with $H=1+d-q'+h$, so

$$
A\le 1+d-q'+h+e=P_2-q'+h.
$$

Adding $q'$ gives $P_3\le P_2+h$, contradicting $h<g$.
Thus every two-site kernel has exponent at least $p^g$.
At a maximizing pair the [strict gain theorem](../tau-track/TauTrack/Corners/InertTwists/StrictGain.lean)
gives the converse and the required extension with finite avoidance.
A pair splitting off the leading two cyclic factors has remaining
exponent $p^{c_2}$, proving $g=c_2$.

The same calculation at an odd level $n\ge3$ uses $p^{P_{n-3}}$
in place of $p$ to bring the preceding odd derivatives into $S^+$.
[ReadySource.odd_window](../tau-track/TauTrack/Corners/InertTwists/OddWindow.lean) proves

$$
P_n-P_{n-1}>h\quad\Longrightarrow\quad
P_n+1\le P_{n-3}+P_2+h
$$

whenever $p^h$ kills a two-site positive kernel. At $n=3$ we have
$P_0=1$, so the implication rules out its premise. For higher $n$
the term $P_{n-3}$ can leave room.

## 5. Two pairs and the rational count

To count the factors we need a pair that both attains $P_2$ and
removes the first two positive coordinates. A maximizing singleton
$i$ admits a partner $r$ reaching the pair peak and detecting
$\kappa_{\{i\}}$ at full order. This uses
[adjacent_readings](../tau-track/TauTrack/Corners/InertTwists/AdjacentReadings.lean). The class
$p\kappa_{\{i\}}$ vanishes at $i$ and gives a full positive
coordinate at $r$.

For the reverse coordinate a separate auxiliary prime can detect
both the parent and the scaled child. Reciprocity produces a class
with a full reading at $i$. Subtract a multiple of the first class
to clear $r$. This [triangular change of generators](../tau-track/TauTrack/Corners/InertTwists/DetectedSplit.lean)
lets the second site serve as a detector of the child alone.
The calculation also allows a zero gain.

Repeat with a maximizing triple through this pair, taking a fourth
site detecting the triple. For some four-site support $w$ with
$a(w)\ge P_3$, [PositiveBlocks](../tau-track/TauTrack/Corners/InertTwists/PositiveBlocks.lean) and
[ReadySource.triple_count](../tau-track/TauTrack/Corners/InertTwists/TripleCount.lean) give

$$
S^+\simeq (\mathbb Z/p^d)^2\times(\mathbb Z/p^g)^2\times J_w^+,
\qquad R=p^{2(d+g)}\#J_w^+.
$$

The remaining group has invariant exponents $c_4,c_5,\ldots$ and
is killed by $p^g$. In particular $P_3=P_2$ implies $R=p^{2d}$.
The rational comparison uses restriction to $K$, the rational
point count and the trace upper bound.

If $P_3=m+1$, the four-site support also reaches the ceiling.
The strict group there is trivial. Thus
[ReadySource.counts_of_third](../tau-track/TauTrack/Corners/InertTwists/QuarticTest.lean) gives

$$
\boxed{X_m=p^{2m},\qquad R=p^{2(m-e)}.}
$$

The [deformed norm](DEFORMED-NORM.md#3-why-the-next-coefficient-translates)
provides a point-level test. If the coefficient of degree four on
one triple has not returned after $p^m$ translations by one inverse
generator, its period is $p^{m+1}$ and both counts follow.
[ReadySource.chain_of_quartic](../tau-track/TauTrack/Corners/InertTwists/BeyondTriples.lean) gives the complete
primewise chain when also $e=0$.

For instance the hypothetical peaks $1,2,3,4$ at $m=3$ would
give $X_3=p^6$ and $R=p^4$. The peaks $1,3,3,4$ would instead give
$p^6$ for both. These are implications, with no existence claim for
either profile.

## 6. What remains for BSD

The [odd peak test](PAIR-EXCHANGE.md#6-the-remaining-odd-steps)
still needs $P_2=P_1$ and $P_{\max(2m-1,0)}=m+1$.
[ReadySource.odd_peaks_after_three](../tau-track/TauTrack/Corners/InertTwists/BeyondTriples.lean) removes the
extension check at size two. The only remaining extension checks
are at strictly rising odd levels starting at **size five**.
At depths $m\le2$, the exact test for the supplied source is simply

$$
P_2=P_1\quad\text{and}\quad P_3=m+1.
$$

There is an equivalent test with no quantifier over prescribed
supports. Given the initial equality and endpoint,
[ReadySource.odd_factor_test](../tau-track/TauTrack/Corners/InertTwists/OddFactorTest.lean) asks exactly for

$$
P_{2j+1}\le P_{2j}+c_{2j} \qquad (2\le j<m).
$$

The opposite inequality is [already proved](../tau-track/TauTrack/Corners/InertTwists/LocalPeak.lean).
The first comparison to make is $P_5\le P_4+c_4$. Under the initial
equality $P_4=P_3$, so the four sites in §5 are maximizing. Their
best child has exponent $P_4+c_4$. A proof that this one choice
reaches $P_5$ would settle the step for every maximizing four-site
support.

[The fifth peak](FIFTH-PEAK.md) settles this when $c_4=c_2$.
In general the two-coordinate argument iterates through all heights
with an upper bound on average growth. Section 5 of that note isolates
a necessary obstruction in the case $c_4<c_2$.

[OddMatching](../tau-track/TauTrack/Corners/InertTwists/OddMatching.lean) links the test at the predicted
half-amplitude valuations to strong BSD and matching for a supplied
Siegel–metaplectic datum. The trace lattice relation, uniform exact
witnesses, first plateau, endpoint and later comparisons remain
arithmetic obligations.
