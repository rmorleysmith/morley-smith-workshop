# What the next derivative measures

The [previous argument](SILENT-DERIVATIVES.md) used a bound on the
negative Selmer group over $K$. Here we can test that bound from the
derivatives themselves. At exact trace valuation one there are two
possible sizes, separated by a factor of $p^2$.

[The quadratic count](QUADRATIC-LOWER.md#4-the-first-square-and-the-two-signs)
now distinguishes the two possible rational outcomes when the negative
group is a line. At depth one the rational primary order is then equal
to the quadratic layer order, either one or the first square.

## 1. The decision on one pair

Use the [four-family setup](DERIVATIVE-KERNELS.md) of 17a1, 73a1,
89b1 and 113a1. The theorems require a complete source over an eligible
imaginary quadratic field $K$, the local family input for $W$, odd
$p$, the residual image and local descent conditions, and a source
point divisible by $p^m$ but not $p^{m+1}$ in $W(K)$. The system uses
the doubled point. Identifying $m$ with the predicted amplitude valuation
is a separate arithmetic comparison.

Work at modulus $p^{m+1}$. Put $a(t)=\log_p\operatorname{ord}(\kappa_t)$,
so $a(\varnothing)=1$. Call a prime **detecting** here if it has nonzero
localization of $\kappa_\varnothing$. Write $S^-$ for the negative part
of this Selmer group over $K$ and $A=S^-[p]$ for its subgroup killed by
$p$. The distinction between the two depths matters.

**[Lean]** Suppose $m=1$. Take distinct eligible primes $i,r$, with
$i$ detecting, and suppose their derivative point is indivisible by
$p$ in its level group. Then $a(\{i,r\})=2$. The following table is
[ReadySource.visible_pair](../tau-track/TauTrack/Corners/InertTwists/VisiblePair.lean).

| Orders on the two parents | $\# A$ | $\#\text{Ш}(W/\mathbb Q)[p^\infty]$ | Further conclusion |
|---|---:|---:|---|
| At least one singleton has order $p^2$ | $p$ | $p^2$ | Paired rational layer |
| Both singleton orders divide $p$ | $p^3$ | $1$ | $\#\text{Ш}(W/K)[p^2]=p^2$ |

This decision requires neither a prior bound on $A$ nor proof that a
chosen singleton is globally maximal. The pair and the detection still
have to be supplied. The earlier [local test](SILENT-DERIVATIVES.md#4-a-finite-local-test-at-valuation-one)
allows arbitrary primitive supports under a smallness hypothesis.
It detects *some* point modulo $p^2$ at all but at most one prime.
Here the detecting prime must see the **bottom class** itself.

## 2. Repetition at every maximizing support

Fix an eligible finite support $s$ of sign $\delta$ (negative at even
size, positive at odd size). Assume $a(s)=a>0$ is maximal through
size $|s|$. Let $J$ consist of the Selmer classes of sign $-\delta$
vanishing locally at every prime in $s$. For every $d\ge0$ and every
finite list $F$ of excluded auxiliary primes,

$$
p^d J=0
\quad\Longleftrightarrow\quad
\forall r\notin s\cup F,\quad a(s\cup\{r\})\le a+d.
$$

This is [strict_gain](../tau-track/TauTrack/Corners/InertTwists/StrictGain.lean).
It measures the largest **extension of this particular support**.
A globally maximal next support need not have been reached by this step.

* The edge equality bounds all localizations on the child by $a$
  because deleting a prime returns to the parent's size. Thus
  $p^a\kappa_{s+r}$ belongs to $J$. An annihilator of $J$ bounds every
  such child.
* For the converse take $x\in J$ of order $p^e$, $e>0$. Simultaneous
  detection gives a fresh $r$ seeing $x$ and $\kappa_s$ at full order.
  If the child fell short of $a+e$, its multiple by $p^{a-1}$ would
  be killed by $p^e$ but still singular at $r$. At depth $e$, pairing
  with $x$ gives a nonzero term at $r$. All old terms vanish because
  $x$ is locally zero there. Reciprocity forbids this.
  [strict_rise](../tau-track/TauTrack/Corners/InertTwists/StrictRise.lean)
  proves this direction even without maximality.

This uses the signed local duality and coefficient descent of the
[record argument](DERIVATIVE-RECORDS.md). The empty parent recovers the
singleton shift. At a singleton the opposite group is negative.

[The two-coordinate calculation](WALK-SIZE.md#why-there-are-two-coordinates)
now splits off a pair at the full strict exponent for either sign.
The counting formula there also covers finite maximizing walks.

## 3. Why the order skips a dimension

Every maximizing singleton detects the bottom. Otherwise the edge rule
makes the singleton itself a fixed Selmer class. That forces a still
larger singleton by [FixedOrder](../tau-track/TauTrack/Corners/InertTwists/FixedOrder.lean).

At a detecting prime $i$ the negative unramified local classes killed
by $p$ form a cyclic line. Subtract multiples of the bottom to make any
class in $A$ vanish at $i$. Hence $\#A=p$ exactly when the strict negative
kernel there is zero. In one direction, a nonzero strict class would
give a strict class of order $p$ by taking a multiple. In the other,
the local comparison forces all of $A$ onto the bottom line.
See [LocalTraceLine](../tau-track/TauTrack/Corners/InertTwists/LocalTraceLine.lean)
and [NegativeTest](../tau-track/TauTrack/Corners/InertTwists/NegativeTest.lean).

By [PairCriterion](../tau-track/TauTrack/Corners/InertTwists/PairCriterion.lean)
this is equivalent to no gain on pairs through any one maximizing
singleton, even after finite exclusions. Conversely at **any** trace
depth a single pair satisfying

$$
\operatorname{loc}_i\kappa_\varnothing\ne0,\qquad
a(\{i,r\})>\max(a(\{i\}),a(\{r\}))
$$

certifies $p^2\mid\#A$. Such a pair exists whenever the bound fails
and $r$ can avoid any finite list. This is
[large_iff_pair](../tau-track/TauTrack/Corners/InertTwists/PairWitness.lean).

[Pair exchange](PAIR-EXCHANGE.md#1-two-consequences) upgrades the
local test to a comparison of two independently defined global peaks.
Under the exact-depth hypotheses the residual negative group is a line
exactly when $P_2=P_1$. No quadratic size assumption is needed for
this equivalence.

Why does $p^2\mid\# A$ imply $p^3\mid\# A$? Start at a maximizing
singleton $i$. The three residual classes have the following
localizations, with stars indicating values that are irrelevant.

| Class in $A$ | at $i$ | at the fresh $r$ |
|---|---|---|
| Bottom | nonzero | * |
| Last nonzero multiple of a strict class $x$ | zero | nonzero |
| Last nonzero multiple from the forced pair | zero | zero |

The last class is globally nonzero. Two successive localization kernels
and this surviving element give three factors of $p$.
[NegativeCube](../tau-track/TauTrack/Corners/InertTwists/NegativeCube.lean)
formalizes the count.

The divided trace has order $p^{m+1}$ in Selmer, contributing $p^m$
to the image of multiplication by $p$. Thus
$p^m\#A\mid\#\operatorname{Sel}_{p^{m+1}}(W/K)$ by
[NegativeBudget](../tau-track/TauTrack/Corners/InertTwists/NegativeBudget.lean).
At $m=1$ the [deep Kolyvagin bound](../tau-track/TauTrack/KolyvaginDeep/Main.lean)
caps the latter order at $p^4$. The large case exhausts this bound.
No primitive singleton can then exist, so the rational exponent
criterion gives trivial rational primary Ш. This proves
[ReadySource.negative_cases](../tau-track/TauTrack/Corners/InertTwists/NegativeCases.lean)
independently of the supply of a primitive pair.

## 4. What differentiation does to a cycle

For $q=\exp(2\pi i t)$, the Euler operator $q\,d/dq$ multiplies
$q^j$ by $j$. For the branch $f(t)=\exp(2\pi i t/3)$, differentiation
multiplies $f$ by $2\pi i/3$, while unit translation multiplies it by
$\exp(2\pi i/3)$. Three translations return to $f$. Repeated ordinary
differentiation also changes the magnitude.

The Kolyvagin operator comes from a finite polynomial calculation. With $N_n(X)=\sum_{j=0}^{n-1}X^j$, put

$$
D_n(z)=(X N_n'(X))|_{X=z}=\sum_{j=0}^{n-1}jz^j.
$$

[NormDerivative](../tau-track/TauTrack/Corners/InertTwists/NormDerivative.lean)
identifies evaluation at the group ring generator with Tau Ceti's
Kolyvagin operator, used by
[HeegnerSystem.derivativePoint](../tau-track/TauTrack/Kolyvagin/HeegnerSystem.lean).
Differentiate **before** imposing $X^n=1$. Otherwise the derivative of
the defining relation would have to vanish too. The polynomial norm
uses powers starting at zero. Tau Ceti's lifted norm starts at one,
and the evaluations agree on a full cycle.

[Barbeau's arithmetic derivative](DEFORMED-NORM.md#1-what-the-arithmetic-derivative-measures)
supplies a different ingredient. Its logarithmic weight on each
auxiliary prime reduces to $-1$. Using that weight to deform all
the norms at once gives [a return time](DEFORMED-NORM.md#3-why-the-next-coefficient-translates)
equal to the order of the derivative class.

At a nontrivial $n$th root of unity $z$, the unweighted sum vanishes
and $(z-1)D_n(z)=n$. For the selected [η² shear](../tau-track/TauTrack/Corners/InertTwists/EtaShear.lean),
write $z_a=\exp(2\pi i a/12)$. Then

$$
z_a^n=1\iff 12\mid an,\qquad
D_{12}(z_a)+D_{12}(z_{-a})=-12\quad(12\nmid a).
$$

At $z=1$ the moment is $66$. See
[EtaMoment](../tau-track/TauTrack/Corners/InertTwists/EtaMoment.lean).

[EtaZetaMoment](../tau-track/TauTrack/Corners/InertTwists/EtaZetaMoment.lean)
checks the logarithmic derivative on the upper half-plane, including
convergence of the expansion. With $q=e^{2\pi i\tau}$,

$$
q\frac{d}{dq}\log(\eta^2)
=-\zeta(-1)E_2(\tau)
=\frac{1}{12}-2\sum_{n\ge1}\sigma_1(n)q^n.
$$

Thus multiplying this derivative by the sum of the two opposite
nontrivial shear moments gives $-E_2$. The constant uses the
analytically continued zeta value. The ordinary positive-integer
sum diverges.

**An arithmetic restriction.** At auxiliary level $3^N$, $N\ge2$,
the residue prime $\ell$ satisfies $9\mid\ell+1$ and $3\mid a_\ell$.
In particular $\ell$ is odd. The two rational points inject into the
good reduction, so $a_\ell$ is even. Thus $6\mid a_\ell$ and the two
opposite shear phases coincide. Only $(z_a,D_{12}(z_a))=(1,66)$ or
$(-1,-6)$ remain. See [TraceParity](../tau-track/TauTrack/Corners/InertTwists/TraceParity.lean)
and [AuxiliaryShear](../tau-track/TauTrack/Corners/InertTwists/AuxiliaryShear.lean).

This limits what the phase can encode. The fixed length 12 in the
character calculation differs from the arithmetic orbit length
$\ell+1$. No identification of the complex phase with the Selmer
sign or a test for the two counts from the phase alone has been made.
The remaining task is to produce the matching trace and visible
derivative witnesses uniformly across the families.
