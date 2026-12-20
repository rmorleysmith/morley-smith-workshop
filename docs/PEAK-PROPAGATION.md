# When does a local maximum reach the global peak?

**[Lean, conditional arithmetic application]** One successful walk of
$N$ pairs forces the same peak gains at **every** earlier maximizing
even support, including supports disjoint from the walk. No swap path
or primitive endpoint is needed. A separate two-sign argument gives
a way to dispense with the walk.

Here are the two questions that matter. Fix the modulus $p^{m+1}$.
Write $s+r$ for adjoining a fresh auxiliary prime. Put

$$
a(s)=\log_p\operatorname{ord}(\kappa_s),\qquad
P_j=\max_{|s|\le j}a(s).
$$

A maximizing support $s$ has $a(s)=P_{|s|}$. A local maximum here is
the **best value among the children of that prescribed support**.

* **Adjacent sizes.** Can a child reach $P_{|s|+1}$?
* **Pairs.** If $|s|=2n$, can a child already reach $P_{2n+2}$?
  This is the stronger condition used by the [walk](WALK-SIZE.md).
  A second prime detecting the parent and child then completes the pair.

All positive extension statements below allow an arbitrary finite
list of primes to avoid. The support size is unbounded. The coefficient
depth stays fixed throughout each tower.

## 1. What the first two sizes decide

Use the [four-family hypotheses](DERIVATIVE-KERNELS.md) for the
twists of 17a1, 73a1, 89b1 and 113a1. Fix the local family data,
an eligible complete source over $K$ with $q$ unramified, an odd
prime $p$ and the residual image hypothesis. Suppose the base point
is **not** divisible by $p^{m+1}$. Consider the lower bound over $K$

$$
p^{\max(2m-1,0)}\mid
\#\text{Ш}(W/K)[p^{m+1}]. \tag{K}
$$

[ReadySource.depth_of_quadratic](../tau-track/TauTrack/Corners/InertTwists/QuadraticTest.lean) forces the base
point to be divisible by $p^m$. Indeed at $m>0$ any failure would
give the earlier upper bound $p^{2m-2}$ over $K$. Thus the trace depth
is exact and the doubled system has $a(\varnothing)=1$.

Under these assumptions [ReadySource.quadratic_peaks](../tau-track/TauTrack/Corners/InertTwists/QuadraticPeaks.lean)
gives **adjacent attainment for every maximizing support of either
parity** and $P_{2m}=m+1$. A primitive derivative is therefore attained
by size $2m$. The following four statements are equivalent.

1. Every maximizing even support has a child reaching through the
   next even size.
2. $P_2=P_1$.
3. $p^2\nmid\#S^-[p]$, where $S^-$ is the negative part of the
   Selmer group **over $K$ at modulus $p^{m+1}$**.
4. $\#\text{Ш}(W/\mathbb Q)[p^\infty]=p^{2m}$.

**Update at exact trace depth.** [Pair exchange](PAIR-EXCHANGE.md)
proves the equivalence of items 2 and 3 without assuming (K).
It also gives adjacent attainment from every maximizing singleton.
All even jumps are bounded by $P_2-P_1$. When this is zero,
[only rising odd steps](PAIR-EXCHANGE.md#6-the-remaining-odd-steps)
need further extension arguments.
Items 1 and 4 in this comparison still use (K).

[The third peak](TRIPLE-EXCHANGE.md) gives adjacent attainment from
every maximizing pair as well. It proves $P_3=P_2+c^+_2$ and
$c^+_2=c^+_3$ at exact depth, without (K). The same argument extracts
two pairs of positive factors even when $P_2>P_1$.

[Iteration inside a strict kernel](FIFTH-PEAK.md) bounds the whole
odd tower by $P_1+j(P_3-P_1)$ at size $2j+1$. Under the first plateau
this becomes equality as long as $c^+_{2j}=c^+_2$ for $j\ge1$.

The bottom class is nonzero in $S^-[p]$, so item 3 says precisely
that this space is a line. Item 2 concerns two **global** peaks.
Comparing an arbitrary singleton with a single pair would not test it.
If the negative space is larger, the first even rise is forced.
Adjacent attainment can hold while the pair condition fails.

For example, at $m=1$ assumption (K) asks for a factor of $p$ over
$K$. The ceiling is then reached by size two. In the line case a
singleton already reaches it. In the other case all singleton
exponents are at most one and the peak first reaches two on a pair.
This is a consequence of the bounds, without choosing a visible pair
as in [the earlier test](NEGATIVE-SELMER.md).

## 2. Why a single prefix controls unrelated supports

The proofs in this section and the next use only the general
ring-class system, odd prime, surjective residual image, finite
exclusions, local descent vanishing and $a(\varnothing)=1$. They
do not require (K). Put $S^\pm=\operatorname{Sel}_{p^{m+1}}(W/K)^\pm$
and write $c^\pm_j$ for the descending exponents of the cyclic factors,
starting at index zero and padded by zeros. Set $L_\pm=\log_p\#S^\pm$.
For a support of sign $\delta$ (negative at even size), let $J_s$
be the subgroup of $S^{-\delta}$ vanishing at every prime in $s$.

At each prime the relevant local image is cyclic. Each new zero
condition can therefore remove at most one cyclic coordinate.
[StrictCoordinate](../tau-track/TauTrack/Corners/InertTwists/StrictCoordinate.lean) and [StrictInterlace](../tau-track/TauTrack/Corners/InertTwists/StrictInterlace.lean)
apply the cyclic kernel inequality of
[KolyvaginDeep/Structure](../tau-track/TauTrack/KolyvaginDeep/Structure.lean)
directly at the working depth. [extension_peak](../tau-track/TauTrack/Corners/InertTwists/LocalPeak.lean) gives

$$
\max_{r\notin s\cup F}a(s+r)
= a(s)+\log_p\exp(J_s)
\ \ge\ a(s)+c^{-\delta}_{|s|}.
$$

Here $\exp(J_s)$ is the group exponent and $F$ is any finite list.
The upper inequality on children follows by scaling a child into
$J_s$. Simultaneous detection and reciprocity give the reverse
inequality, as in [the strict gain argument](NEGATIVE-SELMER.md).

A successful maximizing pair splits off the two largest factors of
the positive strict group. [PairFactors](../tau-track/TauTrack/Corners/InertTwists/PairFactors.lean) and
[PrefixFactors](../tau-track/TauTrack/Corners/InertTwists/PrefixFactors.lean) track the entire remaining list.
After $n$ such pairs its $j$th exponent is $c^+_{2n+j}$. Thus if the
next pair succeeds, $P_{2n+2}=P_{2n}+c^+_{2n}$. Every other maximizing
support of size $2n$ has at least that much extension capacity by the
inequality above. This is how a comparison between disjoint supports
can avoid constructing [exchange paths](GLOBAL-EXCHANGE.md).

Define the nonnegative difference

$$
D_n=P_{2n+2}-P_{2n}-c^+_{2n}.
$$

[UniversalSteps](../tau-track/TauTrack/Corners/InertTwists/UniversalSteps.lean) and [PeakDefect](../tau-track/TauTrack/Corners/InertTwists/PeakDefect.lean) prove
the equivalence of a walk of $N$ maximizing pairs from the empty
support, the pair condition for every maximizing even support of
size below $2N$, and $D_n=0$ for all $n<N$. For any maximizing support
of size $2n$ the best child falls short by at most $D_n$. At the end
of **any successful prefix** of length $n$ the shortfall is exactly
$D_n$. Rechoosing the primes on that prefix cannot repair the first
positive difference.

## 3. Counting the missing powers of p

[PeakAccount](../tau-track/TauTrack/Corners/InertTwists/PeakAccount.lean) gives the exact identity for $N\ge m$

$$
2(P_{2N}-1)=L_+ +
\sum_{n<N}(c^+_{2n}-c^+_{2n+1})+2\sum_{n<N}D_n .
$$

Indeed there are at most $2m$ nonzero positive factors, since any
more would force $m+1$ gains starting from one, past the ceiling
$m+1$. The formula follows by summing the definition of $D_n$ and
pairing consecutive exponents. For smaller $N$ replace $L_+$ by the
sum of the first $2N$ exponents.

[MissBudget](../tau-track/TauTrack/Corners/InertTwists/MissBudget.lean) gives a bound over **all** sizes. If $F$
is any finite set of indices $n$ at which even one maximizing support
of size $2n$ fails the pair condition, then

$$
L_+ + 2|F| \le 2m .
$$

This counts sizes. It gives no bound on how many supports can fail
at the same size, or on how late an exceptional size can occur.

[PeakSaturation](../tau-track/TauTrack/Corners/InertTwists/PeakSaturation.lean) and [TraceTower](../tau-track/TauTrack/Corners/InertTwists/TraceTower.lean) give
a useful converse to the walk formula. For $N\ge m$ at exact source
depth, universal pair attainment through $N$ steps is equivalent to
rational primary order $p^{2(P_{2N}-1)}$. Divisibility by just
$p^{\max(2(P_{2N}-1)-1,0)}$ already suffices. The identity leaves
at most one unit of length unaccounted for, while any positive $D_n$
costs at least two. The [finite walk theorem](WALK-SIZE.md) then
gives exact equality, removing the possible last unit.

## 4. Why the negative sign changes the answer

[NegativeFactors](../tau-track/TauTrack/Corners/InertTwists/NegativeFactors.lean) applies the same local inequality
one size later. For every $n$,

$$
P_{2n+1}-P_{2n}\ge c^+_{2n},\qquad
P_{2n+2}-P_{2n+1}\ge c^-_{2n+1}.
$$

In particular $D_n\ge c^-_{2n+1}$. The leading negative coordinate
is left out. There are at most $2m+1$ nonzero negative coordinates.
The two-sign calculation in [JointSteps](../tau-track/TauTrack/Corners/InertTwists/JointSteps.lean) uses

$$
2m+c^-_0\ \le\ L_+ + L_- + 1 .
$$

To see why this works, pair the negative coordinates starting with
indices $(1,2)$, then $(3,4)$, and so on. Their total length beyond
the first is at most twice the sum of the odd-indexed exponents.
By the previous section the sum of the $D_n$ is at most
$(2m-L_+)/2$. There is less than one integer of room between these
two sums. Consequently

$$
D_n=c^-_{2n+1},\qquad
P_{2n+1}-P_{2n}=c^+_{2n},\qquad
P_{2n+2}-P_{2n+1}=c^-_{2n+1}.
$$

The lower bound on **every** local maximum now equals the global
next peak. The pair condition is equivalent to $c^-_1=0$ by the
descending order. [FirstPairTest](../tau-track/TauTrack/Corners/InertTwists/FirstPairTest.lean) identifies this
with the residual line via a maximizing singleton.

Why does (K) suffice? At odd $p$, the two maps $x\mapsto x\pm\tau x$
for complex conjugation give the size formula in [SignedSize](../tau-track/TauTrack/Corners/InertTwists/SignedSize.lean).
The sum $L_++L_-$ is the length of the entire quadratic Selmer group.
The workshop's rank-one theorem over $K$ counts $m+1$ units from
points in addition to the length of the indicated part of Ш. Apply
(K) and $c^-_0\le m+1$.

## 5. Returning to the four families

For a Gross prime $p$ put $B=A/2$ and $m=v_p(|B|)$. With the local
family input, the following are equivalent.

* An original higher derivative chain at $p$.
* A trace witness at $p^{m+1}$ and
  $p^{\max(2m-1,0)}\mid\#\operatorname{Sel}_{p^m}(W/\mathbb Q)$.
* A complete trace witness at $p^{m+1}$ satisfying (K) and the
  residual negative line test over its own field $K$.

See [PeakMatching](../tau-track/TauTrack/Corners/InertTwists/PeakMatching.lean) and [QuadraticTest](../tau-track/TauTrack/Corners/InertTwists/QuadraticTest.lean).
In the rational direction [PeakTower](../tau-track/TauTrack/Corners/InertTwists/PeakTower.lean) builds a nested
walk, then a chain ending in a primitive derivative. Once the rational
bound holds, every eligible witness at this depth works, even on a
different auxiliary field. In the quadratic direction the two local
conditions have to hold over the **same** field. For the converse the
rational Selmer group injects into the quadratic Ш layer and the
first-pair equivalence recovers the negative test.

Assume in addition $2B$ belongs to the trace lattice. The local family
theorems `strong_iff_chains` and `matches_iff_quadratic` identify
strong BSD, or matching for a supplied Siegel–metaplectic datum, with
these tests at every odd prime dividing $|B|$. The field may depend
on $p$. This is a conditional equivalence. The trace lattice relation
and a uniform proof of the arithmetic tests remain open.

[The quadratic lower bound](QUADRATIC-LOWER.md) now gives a converse
at exact trace depth. A primitive point on any support $w$ reduces
(K) to adjacent attainment before size $|w|$. For a primitive pair
it suffices to detect a single first derivative at one of its primes.
These criteria supply the count independently of the predicted
rational size. The [three cases at depth one](QUADRATIC-LOWER.md#4-the-first-square-and-the-two-signs)
record precisely what remains for the rational conclusion.
