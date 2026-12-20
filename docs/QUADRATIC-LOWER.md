# How large is the quadratic Ш layer?

**Lean, conditional arithmetic application.** There are two ways to
prove the quadratic lower bound without inserting a rational order.
One counts consecutive gains of either sign. The other uses a
primitive pair of primes. The [ray transfer](RAY-TRANSFER.md)
supplies the needed cohomology class for either site. At trace
depth one an indivisible derivative of any support size suffices.
[Pair exchange](PAIR-EXCHANGE.md) gives a lower bound in terms of
the first two peaks at every trace depth.

## 1. The sharp count

Take the [four-family hypotheses](DERIVATIVE-KERNELS.md) for a twist
$W=E^{-q}$ at level 17, 73, 89 or 113. Fix a complete eligible source
over an imaginary quadratic field $K$ unramified at $q$, an odd prime
$p$ with surjective residual image and **exact** source depth $m$.
The base point belongs to $p^m W(K)$ and lies outside $p^{m+1}W(K)$.
The local family hypotheses supply the local descent conditions.
Write

$$
X_m=\#\text{Ш}(W/K)[p^{m+1}],\quad
S=\operatorname{Sel}_{p^{m+1}}(W/K),\quad
a(s)=\log_p\operatorname{ord}(\kappa_s),\quad
P_j=\max_{|s|\le j}a(s).
$$

All derivatives belong to the doubled system at this same modulus.
[ReadySource.quadratic_data](../tau-track/TauTrack/Corners/InertTwists/QuadraticLower.lean) gives
$\#S=p^{m+1}X_m$, $X_m\mid p^{2m}$, $a(\varnothing)=1$ and a class
$z\in S^-$ with $p^m z=\kappa_\varnothing$. The signs are the two
eigenvalues of conjugation. Even supports have sign $-$ and odd
supports have sign $+$.

Write $A(t)$ for this extension property. For each $s$ of size
$j<t$ with $a(s)=P_j$, some fresh $r$ gives $a(s+r)=P_{j+1}$.
This quantifies over all maximizers at finitely many sizes. There
can be infinitely many supports at any positive size.

**The first two steps always work under the stated hypotheses.**
[Pair exchange](PAIR-EXCHANGE.md) gives $A(2)$ with arbitrary finite
avoidance at the second step. In particular

$$
p^{2(P_2-1)}\mid X_m\mid p^{2m}.
$$

If the pair peak reaches $m+1$ this determines the full count.
**The third step also holds.** [Triple exchange](TRIPLE-EXCHANGE.md)
gives $A(3)$, so $p^{2(P_3-1)}\mid X_m$ without a primitivity test.
A first failure of adjacent attainment must start at a support of
size at least three. Under $P_2=P_1$ it must start at an even size
at least four. A [full quartic period](DEFORMED-NORM.md#a-full-quartic-period)
determines both counts even when the first two peaks differ.
[Iteration on a common parent](FIFTH-PEAK.md#6-return-to-the-arithmetic)
gives $A(2j+1)$ under the initial plateau whenever $c_{2j}=c_2$
for $j\ge1$. Each repeated pair then contributes $2c_2$ to the
exponent of the lower divisor.

* For any $t$, $A(t)$ implies $p^{2(P_t-1)}\mid X_m$.
* For $n\ge m$, put $e=2(P_{2n}-1)$. Then $X_m\mid p^e$ and

$$
A(2n)\quad\Longleftrightarrow\quad X_m=p^e
\quad\Longleftrightarrow\quad p^{\max(e-1,0)}\mid X_m .
$$

These are [ReadySource.quadratic_of_adjacent](../tau-track/TauTrack/Corners/InertTwists/QuadraticWalk.lean) and
[ReadySource.quadratic_walk](../tau-track/TauTrack/Corners/InertTwists/QuadraticWalk.lean). In particular, a failure
at any earlier size costs at least two powers of $p$ relative to the
peak. The peak itself can be below the ceiling $m+1$.

Taking the ceiling into account, [ReadySource.quadratic_sharp](../tau-track/TauTrack/Corners/InertTwists/QuadraticWalk.lean)
gives the following exact version of [(K)](PEAK-PROPAGATION.md).

$$
p^{\max(2m-1,0)}\mid X_m
\quad\Longleftrightarrow\quad X_m=p^{2m}
\quad\Longleftrightarrow\quad A(2m)\ \text{and}\ P_{2m}=m+1 .
$$

Given **any** indivisible derivative point on $w$,
[ReadySource.quadratic_iff_adjacent](../tau-track/TauTrack/Corners/InertTwists/PrimitiveHorizon.lean) reduces the
full count to $A(|w|)$. Indeed $P_{|w|}=m+1$ by [full_at](../tau-track/TauTrack/Corners/InertTwists/ChainData.lean).
Conversely the full count propagates to all sizes by
[ReadySource.quadratic_peaks](../tau-track/TauTrack/Corners/InertTwists/QuadraticPeaks.lean). Thus if the count
falls short, [ReadySource.blocked_before](../tau-track/TauTrack/Corners/InertTwists/PrimitiveHorizon.lean) locates
an earlier maximizing support whose every child falls strictly short
of the next peak. That support need not be contained in $w$.

## 2. Why each gain enters twice

Let $J_s^\delta$ consist of classes in $S^\delta$ vanishing at all
primes of $s$. When adjoining $r$, the quotient
$J_s^\delta/J_{s+r}^\delta$ is exactly the image at $r$. A class
with local order $p^d$ contributes a divisor $p^d$ to the index.
This is [strict_site_factor](../tau-track/TauTrack/Corners/InertTwists/AdjacentReadings.lean).

Suppose $s$ has sign $\delta$, order exponent $a=P_j$, and a
maximizing child $s+i$ has exponent $a+d=P_{j+1}$. Scaling the
child by $p^a$ gives an element of $J_s^{-\delta}$ of order $p^d$.
Simultaneous detection and reciprocity choose a fresh $r$ seeing
both the full parent and this class. Its child must again have
exponent $a+d$. For $d=0$ it suffices to detect the parent alone.
The new prime may avoid any finite list. See
[adjacent_readings](../tau-track/TauTrack/Corners/InertTwists/AdjacentReadings.lean) and [strict_rise](../tau-track/TauTrack/Corners/InertTwists/StrictRise.lean).

At this step the opposite-sign index contributes $p^d$. The new
class $p^a\kappa_{s+r}$ has order $p^d$ and vanishes on **all**
of $s+r$, by the parent bound and the local order identity. It
supplies the incoming factor at the next step, where detection of
the full parent automatically detects this scaled class. If the
walk ends here, the residual group itself still contains the class.

[adjacent_tail](../tau-track/TauTrack/Corners/InertTwists/AdjacentLower.lean) expresses this by induction. With
incoming exponent $b$ and $h$ steps remaining, the divisor of
$\#J_s^\delta\,\#J_s^{-\delta}$ is

$$
p^{b+2(P_{j+h}-a)}.
$$

At the start the incoming class is $z$. Seeing its last residue
$\kappa_\varnothing$ forces local order $p^{m+1}$. Cancel that
factor against the trace in $\#S$ to get the claimed lower bound.
For example, gains $1,1$ after the empty support contribute
$p^2p^2$ even when the second gain belongs to the negative sign.

For the converse, let $c_j^\pm$ be the descending invariant factor
exponents of $S^\pm$, padded by zeros. The
[earlier identities](PEAK-PROPAGATION.md#4-why-the-negative-sign-changes-the-answer)
give successive gain bounds $c^+_{2j}$ and $c^-_{2j+1}$.
Pairing consecutive factors within each sign leaves $c^-_0\le m+1$
for the trace. At $n\ge m$ all the factors have been included. Any
gain exceeding its compulsory bound costs two units in the doubled
peak. Consequently even one unit of slack forces equality in each
gain bound. Interlacing then forces every maximizing support to
attain the next peak. See [SignedPeak](../tau-track/TauTrack/Corners/InertTwists/SignedPeak.lean).

## 3. A test requiring no global maximum

There is a [test on the cubic coefficient](DEFORMED-NORM.md#5-the-first-possible-pair-shortfall)
of the simultaneous norm for a pair. If one inverse generator moves
this coefficient after $p^m$ steps modulo $p^{m+1}$, the pair is
primitive. At a maximizing parent of either parity, the same
[period test on extensions](DEFORMED-NORM.md#4-reading-the-localization-kernel)
also detects the exponent of the opposite-sign strict group.

Let $w$ be a pair whose derivative point is indivisible by $p$.
Then [ReadySource.quadratic_of_primitive_pair](../tau-track/TauTrack/Corners/InertTwists/EveryRise.lean) gives
$X_m=p^{2m}$. The proof goes through three alternatives. Each
suffices, and [corestriction](RAY-TRANSFER.md) now supplies the third.

1. Some prime of $w$ detects $\kappa_\varnothing$.
2. Some prime of $w$ detects $\kappa_{\{r\}}$ for some
   auxiliary $r$, possibly outside $w$.
3. Some nonzero fixed class over $K$ satisfies the Selmer conditions
   away from $w$. All conditions at the primes of $w$ may be dropped.

These alternatives define [VisibleSupport](../tau-track/TauTrack/Corners/InertTwists/VisibleSupport.lean). For item
3 it suffices to give a
nonzero $H^1(\mathbb Q,W[p])$ class with the Kummer condition away
from the rational primes of $w$. The class need not satisfy the ordinary
rational Selmer conditions everywhere. [ResidualProbe](../tau-track/TauTrack/Corners/InertTwists/ResidualProbe.lean)
lifts it to the working modulus using $W(\mathbb Q)[p]=0$.
[RationalRelax](../tau-track/TauTrack/Corners/InertTwists/RationalRelax.lean) proves uniqueness of the lift of each
inert prime and checks that restriction preserves the remaining
conditions and is injective. See [PointLower](../tau-track/TauTrack/Corners/InertTwists/PointLower.lean).

[ReadySource.quadratic_of_visible](../tau-track/TauTrack/Corners/InertTwists/QuadraticLower.lean) also works for
an even primitive support if all smaller sizes are bounded by $P_1$.
No negative line hypothesis is used. Here is why the test works.

* Write $P_1=d+1$. If $p^{2k}\nmid X_m$, [JointLower](../tau-track/TauTrack/Corners/InertTwists/JointLower.lean)
  and [TraceShortfall](../tau-track/TauTrack/Corners/InertTwists/TraceShortfall.lean) force $d<k$ and
  $p^{k-d-1}S^-\subseteq\langle z\rangle$. Indeed the positive group
  already contributes $p^{2d}$. At a maximizing singleton subtract a
  multiple of $z$ from a negative class to make its localization zero.
  A remainder of order at least $p^{k-d}$ would supply the missing
  square via the strict splitting, independently of the trace factor.
* Take $k=m$. At every site of $w$ the local order exponent is at
  most $d+1$ by deleting one prime. Thus $p^{d+1}\kappa_w\in S^-$.
  [BoundedShadow](../tau-track/TauTrack/Corners/InertTwists/BoundedShadow.lean) puts the nonzero $p^m\kappa_w$
  on the bottom line. It vanishes locally on $w$, ruling out item 1.
  A replacement of any site by a prime $r$ detecting the bottom
  cannot be primitive, by the same argument on that replacement.
* Consequently the fixed class $p^m\kappa_{w+r}$ vanishes at every
  original site, is singular at $r$ and satisfies the Selmer
  conditions elsewhere. This follows from the order identity on
  each deletion. See [PrimitiveChildren](../tau-track/TauTrack/Corners/InertTwists/PrimitiveChildren.lean) and
  [ResidualChild](../tau-track/TauTrack/Corners/InertTwists/ResidualChild.lean).
* A nonzero class as in item 3 would give a nonzero residual class.
  Choose $r$ detecting it and the bottom simultaneously. Reciprocity
  forces cancellation of a nonzero term at $r$ by a term on $w$,
  where every such term vanishes. This proves [relaxed_zero](../tau-track/TauTrack/Corners/InertTwists/RelaxedZero.lean).
  In particular all singleton orders are at most $p$.
* For a detecting $r$, comparison in the cyclic singular quotient
  makes every fixed residual class satisfying the conditions away
  from $r$ a multiple of $p^m\kappa_{w+r}$. After subtraction the
  difference is everywhere Selmer and hence zero. For a nondetecting
  $r$ the singleton is already everywhere Selmer. Thus **every**
  singleton vanishes locally throughout $w$, ruling out item 2.
  See [SingularResidue](../tau-track/TauTrack/Corners/InertTwists/SingularResidue.lean) and [SilentSingletons](../tau-track/TauTrack/Corners/InertTwists/SilentSingletons.lean).

## 4. The first square and the two signs

At any depth, [ReadySource.quadratic_gap](../tau-track/TauTrack/Corners/InertTwists/QuadraticGap.lean) gives
$X_m=1$ or $p^2\mid X_m$. Fix **any** maximizing singleton $i$.
Then $X_m\ne1$ if and only if, outside a prescribed finite list
and distinct from $i$, there exists $r$ with $a(\{i,r\})>1$.
The theorem [ReadySource.quadratic_iff_pair](../tau-track/TauTrack/Corners/InertTwists/QuadraticGap.lean) allows
the list to be chosen in advance. It does not say that every pair
through $i$ works.

A rise $a(u)>1$ on **any** support forces the first square.
In a putative shortfall the singletons are flat and $S^-[p]$ is a
line. [RiseLine](../tau-track/TauTrack/Corners/InertTwists/RiseLine.lean) and [FirstSquare](../tau-track/TauTrack/Corners/InertTwists/FirstSquare.lean) recover
the residual children by minimizing inside $u$. Every nonempty
support is now visible. Thus [ReadySource.first_square](../tau-track/TauTrack/Corners/InertTwists/EveryRise.lean)
needs no additional local test. By [ReadySource.rise_repeats](../tau-track/TauTrack/Corners/InertTwists/EveryRise.lean)
the rise above one repeats through every maximizing singleton.
The [descent with fixed classes](PAIR-EXCHANGE.md#4-removing-readings-in-a-finite-group)
proves the larger divisor $p^{2(P_2-1)}$ even when the second rise
adds several powers. The [earlier constraints](RAY-TRANSFER.md#the-first-possible-exception)
explain why depth three was the first case to investigate.

At $m=1$, [ReadySource.quadratic_iff_primitive](../tau-track/TauTrack/Corners/InertTwists/DepthOneRise.lean)
identifies $X_1=p^2$ with the existence of a primitive derivative
anywhere. The full list of alternatives from [ReadySource.quadratic_cases](../tau-track/TauTrack/Corners/InertTwists/QuadraticCases.lean)
is below. The table gives constraints, with no assertion that every
row occurs.

| $\#\text{Ш}(W/K)[p^2]$ | $\#\text{Ш}(W/\mathbb Q)[p^\infty]$ | $\#S^-[p]$ |
|---:|---:|---:|
| $1$ | $1$ | $p$ |
| $p^2$ | $p^2$ | $p$ |
| $p^2$ | $1$ | $p^3$ |

## 5. Returning to the conjecture

[The odd peak test](PAIR-EXCHANGE.md#6-the-remaining-odd-steps)
reduces the extension checks to rises at odd sizes once the first
two peaks agree. It retains both the endpoint and the trace inputs.

At the predicted depth $m=v_p(|A/2|)$, impose the
[negative residual line](NEGATIVE-SELMER.md) over this same $K$.
Either [ReadySource.chain_of_primitive_pair](../tau-track/TauTrack/Corners/InertTwists/EveryRise.lean) or
[ReadySource.chain_of_adjacent](../tau-track/TauTrack/Corners/InertTwists/PrimitiveHorizon.lean) then produces the
original derivative chain. [QuadraticTest](../tau-track/TauTrack/Corners/InertTwists/QuadraticTest.lean) connects
the primewise chains, together with $2(A/2)$ in the trace lattice,
to strong BSD in the four families and matching for a supplied
Siegel–metaplectic datum. Uniform trace witnesses, a proof of the
quadratic test and control of the negative sign remain arithmetic
tasks. The third row above explains why the sign matters.

**The residual comparison.** [ReadySource.every_site](../tau-track/TauTrack/Corners/InertTwists/EverySite.lean)
supplies a witness for every admissible prime under the source
and nondivisibility hypotheses. With ordinary Selmer zero the
[image](RESIDUAL-DUALITY.md) is its own orthogonal complement.
The general Poitou–Tate comparison identifies the image with its orthogonal
complement. See Mazur and Rubin,
[Kolyvagin Systems, Theorem 2.3.4](https://citeseerx.ist.psu.edu/document?doi=a56ece1525910e859075c5286873e4ec4b6a0d4c&repid=rep1&type=pdf#page=23)
and [Rubin's lectures, Theorem 1.10.2](https://www.math.uci.edu/~krubin/oldcourses/09.234/lectures.pdf#page=17).
No such duality assertion has been added as an axiom.

**Look-back on involutions.** [RealJ](../tau-track/TauTrack/Corners/InertTwists/RealJ.lean) gives
$\overline{j(a)}=j(a^{-1})$ on CM classes. This is the conjugation
action visible at the source. [TauScaling](../tau-track/TauTrack/Corners/InertTwists/TauScaling.lean) proves
$\tau(\ell^2 n)\equiv\tau(n)\pmod t$ for $t\mid60$ and primes
$\ell\equiv-1\pmod t$. The
[discriminant identity](SILENT-DERIVATIVES.md) explains the common
modular input. [ClassEpsteinLink](../tau-track/TauTrack/S75/ClassEpsteinLink.lean)
identifies class and Hecke series, and
[EpsteinFE](../tau-track/TauTrack/S41/EpsteinFE.lean) treats the
functional equation. The reflection $s\mapsto1-s$ acts on a complex
variable. The alternating signs here come from conjugation on
cohomology, and the exponent two in the count comes from two
localization indices. No critical-line sign change or half-integral
weight multiplier is needed in the proof.
