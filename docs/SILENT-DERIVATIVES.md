# What an exceptional even derivative would force

The [record argument](DERIVATIVE-RECORDS.md#3-two-witnesses-from-one-record)
left an even derivative with no surviving odd ancestor. Two questions
separate here. What do the singletons measure over $\mathbb Q$? Where
could such an even derivative occur over $K$?

The [negative layer and the pair test](NEGATIVE-SELMER.md) now
give an exact test for the bound and a two-prime decision at trace
valuation one. That test uses a prime detecting the bottom class.
[The quadratic argument](QUADRATIC-LOWER.md#3-a-test-requiring-no-global-maximum)
also allows detection of any one singleton. If a primitive pair
fails to give the full quadratic count, every singleton must vanish
locally at both sites, even those defined using other primes.

## 1. The rational exponent

Use the four families and hypotheses of the [proof guide](DERIVATIVE-KERNELS.md).
Fix an odd prime $p$, an eligible imaginary quadratic field $K$, a
complete source and the exact trace valuation $m$. This means the
source point is divisible by $p^m$ over $K$ and is not divisible by
$p^{m+1}$. The ring class system uses twice that point. We need finite
exclusions, surjective residual image, the local descent hypotheses and
the family input, including $\#W(\mathbb Q)=2$. Write
$a(t)=\log_p\operatorname{ord}(\kappa_t)$ at modulus $p^{m+1}$.
In particular $a(\varnothing)=1$, and the zero class has exponent 0.

**[Lean]** For every $k\ge0$,

$$
\left(\forall i,\ a(\{i\})\le k+1\right)
\quad\Longleftrightarrow\quad
p^k\operatorname{Sel}_{p^{m+1}}(W/\mathbb Q)=0
\quad\Longleftrightarrow\quad
p^k\text{Ш}(W/\mathbb Q)[p^\infty]=0 .
$$

Here $\text{Ш}$ denotes the Tate–Shafarevich group. The quantifier runs over
all eligible auxiliary primes at this modulus. Exponent and cardinality
are distinct. For example, for $m=3$ and largest singleton exponent 3,
the primary exponent is $p^2$. That information alone does not count
the shorter pairs.

* [FixedOrder](../tau-track/TauTrack/Corners/InertTwists/FixedOrder.lean)
  detects a nonzero fixed Selmer class $x$ and the bottom class at the
  same prime $i$. If $x$ has order $p^d$ and $a(\{i\})\le d$, lower
  to depth $d$. The contribution at $i$ pairs a class of full local
  order with a singular class of order $p$. It is nonzero. The empty
  support leaves no other term to cancel it. Thus $a(\{i\})>d$.
* [SingletonCriterion](../tau-track/TauTrack/Corners/InertTwists/SingletonCriterion.lean)
  applies this to restrictions of rational Selmer classes. Conversely,
  $p\kappa_{\{i\}}$ is fixed and Selmer by the edge order at $i$.
  It descends to the rational group. This accounts for the shift by one.
* [PrimaryCriterion](../tau-track/TauTrack/Corners/InertTwists/PrimaryCriterion.lean)
  uses odd Selmer comparison and the existing trace bound to cover
  all primary classes. This part needs no assumption on negative Selmer
  classes and no primitive support.

For $m>0$, if **one** primary element survives multiplication by
$p^{m-1}$, a singleton must reach $m+1$. The existing paired lower
bound then meets the trace upper bound. Both rational Selmer at $p^m$
and primary Ш have order $p^{2m}$, with the paired structure of
[PrimaryAlternative](../tau-track/TauTrack/Corners/InertTwists/PrimaryAlternative.lean).
For $m=1$ the two possible primary sizes are therefore $1$ and $p^2$.
This conclusion alone does not decide which occurs.

## 2. Inside the actual witness

Now suppose $a(\{i\})\le1$ for every $i$. There are no nonzero fixed
Selmer classes by the detection argument. Assume also
$p^2\nmid\#S^-[p]$, where $S^-$ is the negative part of the Selmer
group **over $K$ at modulus $p^{m+1}$**. The nonzero bottom class
generates $S^-[p]$. If the doubled source point is $p^m Q$, its divided
trace $Q$ has Kummer class $z$ with $p^m z=\kappa_\varnothing$.
The rational point count makes every Kummer class over $K$ negative.

[NegativeLine](../tau-track/TauTrack/Corners/InertTwists/NegativeLine.lean)
and [TraceLine](../tau-track/TauTrack/Corners/InertTwists/TraceLine.lean)
lift the residual line. Given $x$ of order $p^{b+1}$ in $S^-$, every
element of $S^-$ killed by $p^{b+1}$ is a multiple of $x$. Match its
last nonzero multiple with a multiple of $p^b x$, subtract the
corresponding multiple of $x$ and repeat one layer lower.

Take any support $u$ with $a(u)>1$. Minimize inside $u$ to get
$w\subseteq u$ with $a(w)=b+1>1$ and all proper subsets of exponent
at most one. The following argument requires only this minimality.

1. The edge equalities show that $p^b\kappa_w$ is Selmer and zero at
   all primes of $w$. It is nonzero, so $w$ is even. It spans the same
   order-$p$ line as the bottom class. Thus the bottom also vanishes
   at all these primes. See [SupportRise](../tau-track/TauTrack/Corners/InertTwists/SupportRise.lean).
2. Induct on subsets of $w$. Each proper Selmer parent is zero if odd
   and a multiple of the bottom if even. At a deleted prime the edge
   equality transfers the parent's zero to the child. The conditions
   outside the support already hold. Thus even the unscaled top class
   is Selmer and locally zero on $w$.
   See [SilentSubsets](../tau-track/TauTrack/Corners/InertTwists/SilentSubsets.lean).
3. Apply the lifted line to $p^{m-b}\delta(R)$ for **any** $R\in W(K)$,
   with $\delta$ the Kummer map at the working modulus.
   [TraceSupport](../tau-track/TauTrack/Corners/InertTwists/TraceSupport.lean)
   gives
   $$\forall i\in w,\qquad p^{m-b}\operatorname{loc}_i\delta(R)=0.$$
   At $b=m$ this is full local vanishing. Also $|w|\ge2$.

## 3. Which repetition holds on points?

Under the same flatness and negative size assumptions, take any finite
set of primes killing $z$ locally. There is no size bound. On **every**
subset $t$, [SilentTower](../tau-track/TauTrack/Corners/InertTwists/SilentTower.lean)
gives $\kappa_t=c_t z$, with zero class on odd subsets. Every class
vanishes locally at every prime of the set, including primes outside
its own support. The induction now uses the full cyclic group.

[DerivativeCongruence](../tau-track/TauTrack/Corners/InertTwists/DerivativeCongruence.lean)
identifies equality with a Kummer class in both directions. In the
level group, after the indicated inclusions, this says

$$
D_t P_t \equiv c_t Q \pmod {p^{m+1}}.
$$

Indeed, equality of cocycles modulo a coboundary makes the difference
of division points, corrected by a torsion point, invariant over the
level field. Descend this difference and multiply back. Conversely,
a difference divisible in the level group gives the same descent
class. This is a statement about points at each level. The coefficients
$c_t$ can vary. No repetition of a particular nonzero coefficient has
been proved.

## 4. A finite local test at valuation one

Suppose $m=1$, the negative bound holds and the supplied derivative
point at $u$ is indivisible by $p$. If rational primary Ш is trivial,
[ExceptionalSupport](../tau-track/TauTrack/Corners/InertTwists/ExceptionalSupport.lean)
forces an even $w\subseteq u$ of size at least two with the following
properties.

* Every $K$-point has zero local Kummer class modulo $p^2$ at each
  prime of $w$.
* Every odd subderivative point is divisible by $p^2$ at its own level.
* The top coefficient $c_w$ is prime to $p$. The exceptional point is
  congruent to a unit multiple of the divided **doubled** trace.

Consequently it suffices that **all but at most one** prime of $u$
detect some $K$-point modulo $p^2$. The detecting points may differ.
[SilentSource](../tau-track/TauTrack/Corners/InertTwists/SilentSource.lean)
then gives the exact paired rational count $p^2$. The test is sufficient.
Two primes failing to detect a chosen point do not imply triviality.

The arithmetic tasks are to supply the trace and derivative witnesses,
bound the negative layer and certify the indicated localizations.
The proof does not construct such data for every twist or identify
trace valuation with the predicted amplitude without the comparison
hypotheses in the proof guide.

## 5. The discriminant identity

The cubic and square in the question occur together in
[RealPeriodLattice](../tau-track/TauTrack/Szpiro/RealPeriodLattice.lean).
For the differential used there,

$$
g_2=c_4/12,\quad g_3=c_6/216,\quad
g_2^3-27g_3^2=(c_4^3-c_6^2)/1728=\Delta_W.
$$

In the modular normalization,
[EisensteinTable](../tau-track/TauTrack/S55/EisensteinTable.lean)
gives $E_4^3=j\Delta$ and $E_6^2=(j-1728)\Delta$.
Both powers have weight 12. The factor 1728 divides the difference
when solving for $\Delta$, and multiplies $g_2^3/\Delta_W$ in $j$.
The two representations $1729=1^3+12^3=9^3+10^3$ supply no local
Kummer information in this argument. Stabilizer weights in
[the norm counts](DERIVATIVE-RECORDS.md#5-from-class-numbers-to-gross-squares)
and the order exponents of these Selmer classes enter different
calculations.
