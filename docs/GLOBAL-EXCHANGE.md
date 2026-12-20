# Global exchange and the two intermediate kernels

Can the largest derivative order at one support be reproduced at
another? **A detected exchange preserves every attainable lower bound
in the direction of the exchange.** This gives a way to propagate
maximality, with an exact test for what could stop it. Once a primitive
derivative is reached, propagation is automatic at the same modulus.

[Peak propagation](PEAK-PROPAGATION.md) gives another route between
unrelated supports. A successful prefix from the empty support
determines the peak gains at all earlier sizes. The cyclic kernel
inequality then forces the same gains for every maximizing even
support of those sizes.

For the next step see [How fast can derivative orders grow?](DERIVATIVE-RECORDS.md).
It bounds the gains, compares both conjugation signs and sharpens
the obstruction at trace valuation one.

Use the [higher derivative setup](DERIVATIVE-KERNELS.md) throughout.
Fix the odd prime $p$ and coefficient depth $m+1$. Supports are finite
sets of admissible Kolyvagin places. Write $s+r$ for insertion of a fresh
prime and set

$$
a(s)=\log_p\operatorname{ord}(\kappa_s),\qquad
P_n=\max_{|v|\le n} a(v),\qquad
J_s=\bigcap_{i\in s}\ker(\mathrm{localMap}_i)
\ \subseteq\operatorname{Sel}_{p^m}(W/\mathbb Q).
$$

Here $a(\varnothing)=1$ at exact trace depth. The local map restricts to
$K$, includes coefficients at the next depth and localizes. Keep the
two depths separate. The derivative lives one level above the rational
Selmer group being counted.

## 1. Two different midpoint laws

On a maximizing pair $s\subset s+\ell\subset v=s+\ell+r$ with
$n=|s|$ even, [pair_peaks](../tau-track/TauTrack/Corners/InertTwists/WalkChain.lean)
gives

$$
a(s)=P_n,\qquad a(s+\ell)=P_{n+1}=P_{n+2}=a(v).
$$

The first prime reaches the upper value. The second detects the
parent and the first child, so the edge identity forces the new even
derivative to keep that value. A strict rise rules out averaging the
two even exponents.

The **geometric mean** appears in the rational kernels. On a sharp
walk let $d=P_{n+2}-P_n$. Then

$$
|J_s|=p^d |J_{s+\ell}|,\qquad
|J_{s+\ell}|=|J_{s+r}|=p^d |J_v|,\qquad
|J_{s+\ell}|^2=|J_s|\,|J_v|.
$$

For example, the numerical pattern $p=3$, $m=3$ and $d=2$ starting
at the empty support would read as follows. This illustrates the
formulas without claiming a curve with this jump.

| Quantity | Before | First chosen prime | Both primes |
| --- | ---: | ---: | ---: |
| Derivative order exponent | 1 | 3 | 3 |
| Kernel size | 729 | 81 | 9 |
| Kernel order exponent | 6 | 4 | 2 |

[derivative_midpoint](../tau-track/TauTrack/Corners/InertTwists/KernelMidpoint.lean)
uses both descended witnesses. Each is zero at its own new prime and
has order $p^d$ at the other. In either order the two successive indices
are divisible by $p^d$. Their product is exactly $p^{2d}$ by sharpness,
so each is $p^d$. At $d=0$ subgroup inclusion suffices.
[walk_midpoints](../tau-track/TauTrack/Corners/InertTwists/WalkMidpoint.lean)
proves sharpness successively using the lower bound on the remaining
tail. The two intermediate subgroups have the same size. The argument
does not identify them.

## 2. Comparing unrelated supports

Suppose $a(s)=P_n=A>0$ and $n$ is even. Take **any** $t$ of size $n+1$.
[global_exchange](../tau-track/TauTrack/Corners/InertTwists/GlobalExchange.lean)
chooses $r$ outside both supports and any finite list. Either
$a(s+r)\ge a(t)$ or there is $i\in s\setminus t$ such that

* $u=(s+r)\setminus\{i\}$ is another size-$n$ maximum,
* $i$ detects the full order of both $\kappa_t$ and $\kappa_u$,
* $r$ detects $\kappa_s$ at full order by the simultaneous choice.

Here is the reason for the exchange. Write $C=a(t)$. The choice of $r$
already gives $a(s+r)\ge A$. In the case $a(s+r)<C$, lower the
coefficients to depth $C$ and pair $p^{A-1}\kappa_t$ with $\kappa_{s+r}$.
The term at $r$ is nonzero by local duality. At every prime of $t$ the
first argument is killed by $p$ by deletion of that prime and the bound
$P_n$. The second is locally divisible by $p$ at this depth. Those
terms vanish, including the shared primes. Global reciprocity forces
a nonzero term at some $i\in s\setminus t$. The two local orders there
must reach $C$ and $A$ respectively. Deleting $i$ from $s+r$ gives $u$.
See [ExchangeTerm](../tau-track/TauTrack/Corners/InertTwists/ExchangeTerm.lean)
and [ExchangeLocal](../tau-track/TauTrack/Corners/InertTwists/ExchangeLocal.lean).

Orient a swap from $u$ to $s$ when its incoming prime detects $\kappa_u$
at full order. [path_transfer](../tau-track/TauTrack/Corners/InertTwists/SwapPath.lean)
proves that the largest order available by adding one prime cannot
decrease along such a path. For a two-way swap the largest orders agree.
There is a caution about repetition. If **every** child of $s$ misses
$a(t)$, [repeat_failure](../tau-track/TauTrack/Corners/InertTwists/ExchangeFailure.lean)
gives another such maximum containing a prime outside any prescribed
finite list. Repetition alone cannot prove success.

## 3. Tests for reaching the next even maximum

Continue with the same $s$. Put $C=P_{n+2}$. A **closest maximum** $w$
has size $n+2$, exponent $C$ and largest possible $|w\cap s|$ among
those maxima. [LevelMaximum](../tau-track/TauTrack/Corners/InertTwists/LevelMaximum.lean)
proves existence even though the prime set is infinite.

The following conditions are equivalent under the ring class, residual
image, finite exclusion and local descent hypotheses.

1. Some child of $s$ reaches $C$.
2. Some closest maximum $w$ has a prime $j\in w\setminus s$ where
   $\kappa_w$ has local exponent $C$.
3. For some closest maximum $w$, $p^{C-1}\kappa_w$ fails a Selmer
   condition away from $s$.

For 2 ⇒ 1 delete $j$ to get an odd $t$ still attaining $C$. If the
exchange alternative occurs, $t+i$ is another maximum with strictly
larger overlap with $s$. This contradicts the choice of $w$. For
1 ⇒ 2 append a detecting prime to the successful child. In fact
the first prime can avoid any finite list.
See [ClosestExchange](../tau-track/TauTrack/Corners/InertTwists/ClosestExchange.lean)
and [exterior_iff](../tau-track/TauTrack/Corners/InertTwists/ExteriorPath.lean).

For 3, [missed_iff_away](../tau-track/TauTrack/Corners/InertTwists/MissedPeak.lean)
uses the full local order identity. On failure **every** closest
maximum contributes a nonzero negative class of order $p$, Selmer
away from $s$ and zero at each prime of $w\setminus s$.
If $P_{n+2}>P_{n+1}$, [even_excess](../tau-track/TauTrack/Corners/InertTwists/ExchangeObstruction.lean)
puts the entire difference into the negative Selmer group over $K$.
The class $p^{P_{n+1}}\kappa_w$ has order $p^{P_{n+2}-P_{n+1}}$ and
vanishes on all of $w$ for every maximum of that size.
[peak_local](../tau-track/TauTrack/Corners/InertTwists/LevelPeaks.lean)
recovers each $P_j$ as the largest support localization exponent at
size $j+1$. A plateau alone does not specify the required overlap.

### A test using the positive sign

When $C>A$, there is a fourth equivalent condition. Choose any common
exceptional set $t$. Consider classes $x,y$ at depth $m+1$ fixed under
conjugation, Selmer away from $t$, with local orders dividing $p^A$
at every prime in $t$. Their multiples $X=p^{C-1}x$ and $Y=p^{C-1}y$
are genuine fixed Selmer classes over $K$.

4. For **some** such $t,x,y$, we have $X\ne Y$ but their localizations
   agree at every prime of $s$.

[attain_of_fixed](../tau-track/TauTrack/Corners/InertTwists/FixedExchange.lean)
allows a general fixed class in the exchange argument. Apply it to
$x-y$. Its order exponent is at least $C$, and the last nonzero
$p$-power multiple vanishes at every old prime. This excludes every
possible exchange, forcing a successful child. Conversely the child
itself and zero supply the witnesses with the child's exceptional set.
[miss_iff_detect and exterior_iff_collision](../tau-track/TauTrack/Corners/InertTwists/FixedDetection.lean)
give the exact detection criterion. The common local bounds matter.
They need to be checked again if one enlarges $t$ to combine classes.

## 4. Propagation through the tower

[primitive_tower](../tau-track/TauTrack/Corners/InertTwists/PrimitiveTower.lean)
starts at any primitive derivative and appends one prime at each step,
with full order at each new prime. The finite list to avoid may change
at every step. This statement needs no exchange criterion. The depth
$m+1$ stays fixed while the number of primes grows.

For the walk **from the empty support**, supply a primitive derivative
at $u$ and the following exchange criterion. Fix a finite avoidance list.
For each positive even maximum disjoint from the list, below size $|u|$
and below full order, give a directed path from a maximum passing test 2.
Paths of length zero are allowed. Only the number of sizes is bounded.
There may be infinitely many supports at each size.

[max_walk](../tau-track/TauTrack/Corners/InertTwists/MaxWalk.lean)
constructs a single nested sequence of maximizing pairs.
[walk_to_chain](../tau-track/TauTrack/Corners/InertTwists/WalkChain.lean)
uses the finite prefix through full order. For the four twist families,
assume a complete source, the local family hypotheses, $q$ unramified
in $K$, odd $p$, surjective residual representation and exact trace
depth $m$. With the primitive witness and exchange criterion,
[ReadySource.exact_of_exchange](../tau-track/TauTrack/Corners/InertTwists/ExchangeSource.lean)
gives the rational Selmer and primary Ш orders $p^{2m}$ and the paired
primary structure. [ReadySource.midpoints_of_exchange](../tau-track/TauTrack/Corners/InertTwists/ExchangeMidpoints.lean)
gives both laws in §1 along one sequence, with
$|J_s|=p^{2(m+1-a(s))}$ at every even stage.

**Remaining arithmetic.** The initial primitive derivative and the
exchange criterion are open in general. Given primitivity and bottom
order $p$, failure of the finite chain forces an obstructed even
maximum below $|u|$ outside any fixed finite exclusion list
([obstruction_of_no_chain](../tau-track/TauTrack/Corners/InertTwists/MissedPeak.lean)).
A concrete next target is to find two bounded positive classes as
in test 4 at such a step, or rule out the negative classes in test 3.
This leaves the other trace and matching inputs in the
[BSD application](DERIVATIVE-KERNELS.md#4-closing-the-count) unchanged.

The arguments use the workshop's Kolyvagin system, simultaneous
Chebotarev theorem and local Tate duality. For build and axiom checks
see [verification and sources](DERIVATIVE-KERNELS.md#verification-and-sources).
