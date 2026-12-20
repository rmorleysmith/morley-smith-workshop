# How much of Selmer does one pair see?

At a maximizing support, a nonzero opposite strict class of largest
order $p^d$ leads to **two independent coordinates of order $p^d$**.
The remaining classes are exactly those vanishing at both new primes.
This gives a count even when the derivatives never reach full order.

## The four families

Use the [source and local hypotheses](DERIVATIVE-KERNELS.md) for the
twists of 17a1, 73a1, 89b1 and 113a1. In particular we need an eligible
quadratic field $K$, a complete source, the local family data for $W$,
odd $p$, surjective residual image, and the discriminant condition at
$q$. Here $m$ is the **exact divisibility depth of the source point**
in $W(K)$. The system uses its double. Identifying this $m$ with the
predicted valuation of the half-amplitude is a separate step.

At modulus $p^{m+1}$ write $a(s)=\log_p\operatorname{ord}(\kappa_s)$.
Then $a(\varnothing)=1$. A maximizing support realizes the largest
$a$ among all supports of at most its size.

Assume a **finite walk** $f_0=\varnothing,\ldots,f_m$.
For $n<m$ the support $s=f_n$ is even, maximizing and has $a(s)>0$.
The [MaxPair](../tau-track/TauTrack/Corners/InertTwists/MaxWalk.lean) condition for
$f_{n+1}=s\cup\{i,r\}$ requires distinct fresh primes with

* $a(s+i)$ maximal through size $|s|+2$, including supports unrelated to $s$,
* $r$ detecting both $\kappa_s$ and $\kappa_{s+i}$ at full order.

Here $s+i$ means adjoining $i$. The second prime is available by
simultaneous detection. The first requirement is global and remains
open in general. Only the first $m$ steps are needed.

[Peak propagation](PEAK-PROPAGATION.md) shows that **one** such walk
forces this requirement at every maximizing even support of size
below $2m$. It also gives a test for the entire tower using two
Selmer signs, with no walk supplied.

**[Lean]** With $a_m=a(f_m)$,
[ReadySource.primary_of_walk](../tau-track/TauTrack/Corners/InertTwists/WalkPrimary.lean) proves

$$
\#\operatorname{Sel}_{p^m}(W/\mathbb Q)
=\#\text{Ш}(W/\mathbb Q)[p^\infty]
=p^{2(a_m-1)}.
$$

Consequently the size is $p^{2m}$ **if and only if** the derivative
point at $f_m$ is indivisible by $p$ in its level group. Every missing
unit of order exponent costs a factor $p^2$. For example, a hypothetical
walk at depth three with exponents $1,3,3,3$ gives $p^4$ against a
ceiling of $p^6$. This example illustrates the formula only.

The earlier [chain argument](DERIVATIVE-KERNELS.md) starts with a
primitive endpoint and compares its lower bound with a trace bound.
Here the walk determines the size first. The upper theory still enters
when identifying the whole primary component. For the strong BSD
application we still need the source, trace comparison, global growth
and arithmetic witnesses, including inputs at the other relevant primes.

## Why there are two coordinates

This step works at **either parity**, independently of a walk.
Fix a positive maximizing $s$ of sign $\delta$ and write $A=a(s)$.
In the Selmer group over $K$ at the working modulus let $J_s$ be the
sign $-\delta$ part vanishing at every place of $s$. In the next
display both groups use this same sign. If $J_s\ne0$ has exponent $p^d$,
then outside any finite exclusions there are $i,r$ with

$$
a(s+i)=a(s+r)=A+d,\qquad a(s+i+r)\ge A+d,
\qquad J_s\simeq(\mathbb Z/p^d)^2\oplus J_{s+i+r}.
$$

[StrictReadings](../tau-track/TauTrack/Corners/InertTwists/StrictReadings.lean) and [StrictSplit](../tau-track/TauTrack/Corners/InertTwists/StrictSplit.lean)
supply the primes and the isomorphism. The generators are explicit.

| Class | at $i$ | at $r$ |
|---|---|---|
| $x=p^A\kappa_{s+i}$ | zero | order $p^d$ |
| $y=p^A\kappa_{s+r}$ | order $p^d$ | zero |

1. Choose a class attaining the exponent. Detect it and the parent at
   $i$. The [strict gain theorem](NEGATIVE-SELMER.md#2-repetition-at-every-maximizing-support)
   gives the first child. Repeat with $x$ at $r$. The edge bounds
   give both zeros.
2. [StrictCross](../tau-track/TauTrack/Corners/InertTwists/StrictCross.lean) forces the reverse reading. Apply
   reciprocity to the children at depth $A+d$ using the first child
   scaled by $p^{A-1}$. The term at $r$ forces a site where the second
   child has order $p^{A+d}$. Every original site has order at most
   $p^A$ on that child. Only $i$ remains. Distinguish the scaling for
   this pairing from the scaling $p^A$ that produces the Selmer classes.
3. By [StrictLine](../tau-track/TauTrack/Corners/InertTwists/StrictLine.lean), each signed unramified local image
   lies on a cyclic line. Its full-order reading generates it. Subtract
   the unique two multiples of the displayed generators matching a given
   class. [PairInformation](../tau-track/TauTrack/Corners/InertTwists/PairInformation.lean) proves that this gives
   an additive splitting. [StrictKernel](../tau-track/TauTrack/Corners/InertTwists/StrictKernel.lean) identifies the
   common zero fiber with the enlarged strict group.

## What repeats

[WalkSplit](../tau-track/TauTrack/Corners/InertTwists/WalkSplit.lean) applies the argument to **the prescribed pair**
on a walk. It also handles zero gain, when the strict group is trivial
by the strict gain theorem. For an even support the group $J_s$ has
positive sign. Set $a_n=a(f_n)$. [WalkCount](../tau-track/TauTrack/Corners/InertTwists/WalkCount.lean) gives

$$
\#J_{f_0}=p^{2(a_n-a_0)}\#J_{f_n}.
$$

If one step is flat, every later kernel is trivial by inclusion.
Otherwise $m$ positive gains give $a_m=m+1$, the coefficient ceiling.
Then no extension can gain, so again the final strict group is trivial.
[WalkTerminal](../tau-track/TauTrack/Corners/InertTwists/WalkTerminal.lean) identifies $J_\varnothing$ with rational
Selmer at depth $m+1$ by restriction and fixed-class descent. The
[SharpPrimary](../tau-track/TauTrack/Corners/InertTwists/SharpPrimary.lean) and the two rational points allow
the passage to depth $m$ and to primary Ш.

For the uniform distribution on a finite group, the Shannon sum
$-\sum_x P(x)\log P(x)$ equals the log of its cardinality. Thus
[StrictInformation](../tau-track/TauTrack/Corners/InertTwists/StrictInformation.lean) gives in nats

$$
H(J_s)-H(J_{s+i+r})=2d\log p,\qquad
H(J_{f_0})-H(J_{f_n})=2(a_n-a_0)\log p.
$$

Every pair of readings has exactly one coset of the remaining kernel
as its fiber. This is the same counting principle used for syndromes
of a linear code. The uniform distribution is on classes. No probability
measure on primes, paths, or twists enters the proof. In particular,
missing information alone does not assign likelihoods to possible paths.

## What a conservation law supplies

[PairingCharge](../tau-track/TauTrack/Corners/InertTwists/PairingCharge.lean) uses the sum $F$ of the local Tate–Weil
pairings pulled back by localization. Double the module and set
$C(x,y)=F(x,y)$, $D(x,y)=(x,-y)$ and
$\Omega((x,y),(u,v))=F(x,v)-F(u,y)$. Opposite scaling by a unit
and its inverse preserves $C$. Over any commutative coefficient ring,

$$
C(z+t v)=C(z)+t\Omega(Dz,v)+t^2 C(v).
$$

If $dH=\Omega(v,\cdot)$ annihilates $Dz$, the linear term vanishes.
This is an infinitesimal Noether identity. The arithmetic input is
independent. Global reciprocity sets $C=0$ for two classes satisfying
the Selmer conditions away from the support. Removing one site leaves
the negative of its local term. The reverse reading above uses precisely
that balance and the local order bounds. No nondegeneracy of the
pulled-back form or continuous evolution on Selmer classes is assumed.

See [PHYSICS-LINKS](PHYSICS-LINKS.md) A20 and A26 for the cycle
operator and the separately checked theta evolution.
