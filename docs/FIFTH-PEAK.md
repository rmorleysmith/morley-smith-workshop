# From four primes to five and through a run of equal factors

**The two-coordinate elimination works inside every smaller strict
kernel of one common parent.** This gives a bound at every height and
an exact progression until the first decrease after the leading pair.
The first unresolved case is a strict decrease at the fifth factor.

Use the [four-family hypotheses](QUADRATIC-LOWER.md#1-the-sharp-count)
at levels 17, 73, 89 and 113. Fix a complete eligible source, an odd
prime $p$ and exact trace depth $m$ over the imaginary quadratic field
$K$. Thus the source point is divisible by $p^m$ and indivisible by
$p^{m+1}$. Take the doubled system at modulus $p^{m+1}$. As in
[triple exchange](TRIPLE-EXCHANGE.md), write

$$
a(s)=\log_p\operatorname{ord}(\kappa_s),\quad
P_n=\max_{|s|\le n}a(s),\quad
d=P_1-1,\quad e=P_2-P_1,\quad g=P_3-P_2.
$$

Let $J_t$ be the subgroup of the positive Selmer group $S^+$ vanishing
at the sites of $t$. Write $c_k(V)$ for the descending invariant
exponents of a finite abelian $p$-group $V$, indexed from zero and
padded with zeros. Set $c_k=c_k(S^+)$. We know
$(c_0,c_1,c_2,c_3)=(d,d,g,g)$.

[Main results](#1-what-the-fifth-jump-measures) ·
[Elimination](#2-two-coordinates-inside-a-strict-kernel) ·
[Iteration](#3-keeping-the-same-subtraction) ·
[Strict decreases](#4-where-the-sharp-induction-needs-help) ·
[The triple test](#5-a-local-test-at-the-first-decrease) ·
[Counts](#6-return-to-the-arithmetic)

## 1. What the fifth jump measures

[OddEnvelope](../tau-track/TauTrack/Corners/InertTwists/OddEnvelope.lean) proves at **every** exact depth

$$
P_{2j+1}\le P_1+j(g+e),\qquad P_5\le P_3+g+e.
$$

The slope is $P_3-P_1$. For positive $j$ this bounds the average
increase per two steps from size one. It does not give a bound of
$g+e$ on each individual later jump.

Assume now the first plateau $P_2=P_1$. The [even bound](PAIR-EXCHANGE.md)
gives $P_{2i}=P_{2i-1}$ for $i\ge1$. Combining the new upper bound
with [factor_bound](../tau-track/TauTrack/Corners/InertTwists/LocalPeak.lean) gives

$$
\boxed{c_4\le P_5-P_4\le c_2=g.}
$$

When $c_4=g$, **every maximizing four-site support extends to a
maximizing quintuple**, with the new prime outside any finite list.
The quintuple also attains the peak through size six. See
[ReadySource.fifth_exchange](../tau-track/TauTrack/Corners/InertTwists/RunExchange.lean).

More generally, if $j\ge1$ and $c_{2j}=g$, monotonicity gives
$c_2=c_3=\cdots=c_{2j}=g$. Then [RunCount](../tau-track/TauTrack/Corners/InertTwists/RunCount.lean) proves

$$
\boxed{P_{2i+1}=1+d+ig\quad(0\le i\le j).}
$$

Every maximizer of size less than $2j+1$ extends to one at the next
size. In particular if $g=0$, no later peak can rise. If $g>0$, the
ceiling $m+1$ implies $d+jg\le m$ for any such run.

For example, under the first plateau, $d=3$ and $g=2$ would give
peaks $1,4,4,6,6$ from size zero to four. A fifth factor $c_4=2$
forces $P_5=8$, while $c_4=1$ leaves $P_5=7$ or $8$ before imposing
the ceiling and further arithmetic tests. This illustrates the bounds
without asserting that a twist realizes either choice.

## 2. Two coordinates inside a strict kernel

At a rising odd level $n$ take the
[common parent](TRIPLE-EXCHANGE.md#3-choosing-a-common-parent) $s$
of two maximizing children $s+i,s+r$. Put

$$
A=a(s),\qquad u=P_n-A.
$$

The two classes $x=p^A\kappa_{s+i}$ and $y=p^A\kappa_{s+r}$ vanish on
$s$. Each has a private reading of order $p^u$ at the other child's
new prime and vanishes at its own. In particular $u\le d$.
The point of choosing this parent once is that **the very same two
classes belong to every $J_t$ with $t\subseteq s$**.

For $z\in J_t[p^u]$, subtract multiples of $x,y$ to clear the two
private readings. These subtractions preserve $L_jz$ at each $j\in s$.
Project $J_t$ to its two largest cyclic factors. One of the three
projected classes is a combination of the other two over the integers.
The kernel is killed by $p^{c_2(J_t)}$. If $c_2(J_t)<u$, neither
private class can be that combination, as its private reading has
order $p^u$. Thus the corrected class is the combination modulo
the kernel. If $c_2(J_t)\ge u$ the same bound holds immediately.

In both cases the conclusion is

$$
\boxed{p^{c_2(J_t)}L_jz=0\quad(t\subseteq s,\ j\in s,\ z\in J_t[p^u]).}
$$

[LeadingCoordinates](../tau-track/TauTrack/Corners/InertTwists/LeadingCoordinates.lean) constructs the projections
at the working modulus using the decomposition in
[KolyvaginDeep.Structure](../tau-track/TauTrack/KolyvaginDeep/Structure.lean).
[StrictThird](../tau-track/TauTrack/Corners/InertTwists/StrictThird.lean) performs elimination and
[InteriorParent](../tau-track/TauTrack/Corners/InertTwists/InteriorParent.lean) gives the simultaneous conclusion,
called `InteriorBound` in Lean. The two abstract projections need
not be localizations at auxiliary primes.

## 3. Keeping the same subtraction

A replacement from [detector exchange](../tau-track/TauTrack/Corners/InertTwists/DetectorExchange.lean) can introduce
an extra prime. Call a support $w$ **near** $s$ if all its sites are
in $s$, with at most one exception $r$ for which $L_r\kappa_\varnothing\ne0$. Deleting sites preserves this condition.

[NearEven](../tau-track/TauTrack/Corners/InertTwists/NearEven.lean) proves the even bound within this collection.
When an outside detector is already present, reciprocity against the
divided trace bounds its reading using all the other readings.
Otherwise, if all the old readings are small and the order is too
large, every site is silent on the bottom. Exchanging one site for a
detector stays within the collection and gives the same contradiction.
Thus one never needs a second outside detector.

Here is the step in [InteriorStep](../tau-track/TauTrack/Corners/InertTwists/InteriorStep.lean). Suppose all near
supports of even size $2i$ have order exponent at most $a\ge1$, and
$P_{2i+1}\le a+u$. For a near support $v$ of size $2i+1$,

* deletion bounds all its own readings by $a$, so $p^a\kappa_v$
  belongs to $J_t$ for every $t\subseteq v$,
* the global bound kills this scaled class by $p^u$,
* if some $t\subseteq s\cap v$ has $c_2(J_t)\le b$, §2 bounds
  the original readings at old sites by $a+b$.

When this last test holds for each such $v$, the even bound gives
$a+b+e$ at size $2i+2$. The intersection $s\cap v$ keeps at least
$2i$ old sites. This is why the tests in [InteriorIteration](../tau-track/TauTrack/Corners/InertTwists/InteriorIteration.lean)
only involve subsets of the original parent.

For the uniform bound always choose $t=\varnothing$, so $b=g$.
Set $R_i=P_1+i(g+e)$. For a putative first violation at $2j+1$,
the even bound forces a rise there. Choose its parent and $u$.
Start at $R_0-u\ge1$. Each earlier global odd peak is at most $R_i$,
so the step takes $R_i-u$ to $R_{i+1}-u$. At the parent itself this
says $A\le R_j-u$. Adding back $u$ contradicts the violation.

This is an induction through **all** odd levels. Its cost per step
comes from the third factor of the particular strict group used there.

## 4. Where the sharp induction needs help

Assume $P_2=P_1$ from here on. The target at size $2j+1$ is
$P_{2j+1}=P_{2j}+c_{2j}$. If the upper inequality fails,
[TailDrop](../tau-track/TauTrack/Corners/InertTwists/TailDrop.lean) gives a maximizing support $s+r$, with
$|s|=2j$, and a subset $v\subseteq s$ of size $2i$, $0<i<j$, such that

$$
c_{2i+2}<c_{2i}
\quad\text{and}\quad
c_2(J_t)>c_{2i+2}\quad\text{for every }t\subseteq v.
$$

Why a strict decrease? At each step try to use $b=c_{2i+2}$ in §3.
At $i=0$ the empty set works. While the desired value stays constant,
delete two old sites and reuse the smaller test. Only a decrease can
require a new choice. For the earlier global bounds use the actual
earlier odd peaks. The known lower inequality
$P_{2i+2}+c_{2i+2}\le P_{2i+3}$ gives enough room up to the last
step, where the proposed bound replaces the actual peak.

Thus testing the strict decreases suffices. The exact sufficient
condition in [ReadySource.odd_peaks_of_drops](../tau-track/TauTrack/Corners/InertTwists/RunExchange.lean) checks
each relevant parent of a maximizer and each retained set $v$ there
for some $t\subseteq v$ with $c_2(J_t)\le c_{2i+2}$.
With the first plateau and primitive endpoint this gives the
[odd peak criterion](PAIR-EXCHANGE.md#6-the-remaining-odd-steps).
A failed local test alone does not imply failure of the global comparison.

## 5. A local test at the first decrease

Suppose $P_5>P_4+c_4$. [FifthObstruction](../tau-track/TauTrack/Corners/InertTwists/FifthObstruction.lean) gives
a four-site parent $s$ of a maximizing quintuple, a near triple $v$
and a site $j\in s\setminus v$. For $u=P_5-a(s)$,

$$
\log_p\operatorname{ord}(L_j\kappa_v)>P_3-u+c_4,\qquad
c_2(J_t)>c_4\quad(t\subseteq s\cap v).
$$

Indeed §3 bounds the near pairs by $P_3-u$. If all the triple
readings at the old sites were at most $P_3-u+c_4$, the even
bound at $s$ would contradict $a(s)+u=P_5$. The offending reading
is on a site outside the triple because of the pair bound.

There is an arithmetic way to look for this obstruction. By
[full_singleton_shift](../tau-track/TauTrack/Corners/InertTwists/FifthReading.lean), if a site $r$ reads a
singleton $\{i\}$ at order $p^{P_1}$, the pair $\{i,r\}$ removes the
first two invariant factors. In particular $c_2(J_{\{i,r\}})=c_4$.
Consequently **all** singleton readings between retained sites in
the offending triple fall short of $P_1$.

| Triple | Old sites retained | Distinct ordered readings that must all fall short |
|---|---:|---:|
| Inside the parent | 3 | 6 |
| With an outside detector | 2 | 2 |

The next question is whether the large reading at $j$ forces one of
these readings to be full. [ReadySource.fifth_of_readings](../tau-track/TauTrack/Corners/InertTwists/FifthReading.lean)
proves sufficiency, including extension from every maximizing
four-site support with finite avoidance. The case with one outside detector
has just two ordered readings to investigate. A different route is
to show $c_2(J_t)\le c_4$ directly for a retained subset.

## 6. Return to the arithmetic

For $X_m=\#\text{Ш}(W/K)[p^{m+1}]$ and
$R=\#\text{Ш}(W/\mathbb Q)[p^\infty]$, [run_lower](../tau-track/TauTrack/Corners/InertTwists/RunCount.lean)
gives, whenever $c_{2j}=g$ with $j\ge1$,

$$
p^{2(d+jg)}\mid X_m\mid p^{2m}.
$$

If $P_{2j+1}=m+1$, [run_complete](../tau-track/TauTrack/Corners/InertTwists/SexticTest.lean) gives
$X_m=R=p^{2m}$ and the primewise `ChainInput`. At size five,
[the deformed norm](DEFORMED-NORM.md#3-why-the-next-coefficient-translates)
provides a point test. If $c_4=g$ and one inverse generator on a
quintuple has not returned the degree-six coefficient after $p^m$
translations, [counts_of_sextic](../tau-track/TauTrack/Corners/InertTwists/SexticTest.lean) proves these conclusions.

The [BSD and matching criterion](../tau-track/TauTrack/Corners/InertTwists/OddMatching.lean) still needs the trace
lattice comparison and uniform exact witnesses. The first plateau,
primitive endpoint and control at strict decreases are arithmetic
inputs. The uniform estimate in §1 is independent of these last three
inputs.
