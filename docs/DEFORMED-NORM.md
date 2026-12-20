# One deformed norm and the period of a point

[Two passes](TWO-PASSES.md) · [Cubic origins](CUBIC-ORIGINS.md) · [Secondary descent](SECONDARY-DESCENT.md)

A finite set $s$ of Kolyvagin primes gives a derivative class
$\kappa_s$. How could one read its order before passing to cohomology?
Write $r=|s|$. In the [ring class system](DERIVATIVE-KERNELS.md)
at modulus $p^N$ with $p$ odd, deform every cyclic norm using the
same parameter $T$. Let $C_j$ be the resulting point at degree $j$,
including the transversal sum. Work modulo $p^N$ in the point group
at level $s$. Then

$$
C_0=\cdots=C_{r-1}=0,\qquad C_r=(-1)^r P_s,\qquad
(1-\sigma_i^{-1})C_{r+1}=C_r \quad (i\in s),
$$

where $P_s$ is the usual derivative point. The first assertion is
vacuous for the empty support. For a nonempty support the last
formula gives a cycle, with the **same step in every direction**.

$$
\boxed{\quad \sigma_i^{-n}C_{r+1}=C_{r+1}
    \quad\Longleftrightarrow\quad \operatorname{ord}(\kappa_s)\mid n .\quad}
$$

This is [ring_norm_period](../tau-track/TauTrack/Corners/InertTwists/NormPeriod.lean). The order on the right is
global. The translation on the left takes place on a point over a
ring class field. The cycle can be trivial.

[Arithmetic weights](#1-what-the-arithmetic-derivative-measures) ·
[Coefficient calculation](#2-why-one-parameter-works) ·
[Return times](#3-why-the-next-coefficient-translates) ·
[Strict kernels](#4-reading-the-localization-kernel) ·
[Depth three](#5-the-first-possible-pair-shortfall)

## 1. What the arithmetic derivative measures

For positive integers, Barbeau's arithmetic derivative satisfies
$D(q)=1$ for primes and $D(ab)=aD(b)+bD(a)$. The integral formula and
its normalized form are

$$
D(n)=\sum_{q\mid n,\ q\ {\rm prime}} v_q(n)\frac{n}{q},
\qquad L(n)=\frac{D(n)}n=\sum_q\frac{v_q(n)}q.
$$

The first sum uses exact integer quotients. [ArithmeticWeight](../tau-track/TauTrack/Corners/InertTwists/ArithmeticWeight.lean)
proves the two rules for $D$ and complete additivity of $L$.
Thus $f(n)\mapsto L(n) f(n)$ is a derivation for Dirichlet
convolution by [ellDerivation](../tau-track/TauTrack/CauchyDirichlet/LogDerivation.lean).
See also [the dictionary](DICTIONARY.md#14-key-fact-the-derivations-of-the-dirichlet-algebra-30-nov-2026).

| Additive reading | Weight on the coordinate $v_q$ |
|---|---|
| $\Omega(n)$ | $1$ |
| $\log n$ | $\log q$ |
| $L(n)$ | $1/q$ |

Take $n=\prod_{i\in s}\ell_i$ where the $\ell_i$ are primes
congruent to $-1$ modulo $p^N$. Every factor is a unit at $p$ and
has inverse $-1$ there. The formulas in [ArithmeticResidue](../tau-track/TauTrack/Corners/InertTwists/ArithmeticResidue.lean)
allow repetitions, so $r$ counts multiplicity. They give

$$
n\equiv(-1)^r,\qquad D(n)n^{-1}\equiv-r,\qquad
D(n)\equiv(-1)^{r+1}r\pmod{p^N}.
$$

For the actual conductor $n_s$ of the deep system, the divisibility
of $\ell_i+1$ is part of [the construction](../tau-track/TauTrack/KolyvaginDeep/Main.lean).
The doubled system has source sign $-1$. Its [conjugation law](../tau-track/TauTrack/Kolyvagin/HeegnerSigns.lean)
therefore gives an equality on the **same** cohomology class,

$$
D(n_s)\,\kappa_s=r\,\tau\kappa_s,\qquad \tau\notin G_K .
$$

This is [conductor_derivative_conj](../tau-track/TauTrack/Corners/InertTwists/ArithmeticConductor.lean).
The scalar $D(n_s)$ alone need not determine either the sign or the
size. At $r=p^j$, multiplying by it changes the order exponent $a$
to $\max(a-j,0)$ by [conductor_derivative_order](../tau-track/TauTrack/Corners/InertTwists/ArithmeticOrder.lean).
At $p=r=3$ the scalar is zero modulo three, even when the cubic
coefficient below is nonzero.

## 2. Why one parameter works

Let $A_s$ be the point group, $\Gamma_s$ its abelian Galois group,
$y_s$ the Heegner point and $R_s$ the chosen transversal. Write
$m_i=\ell_i+1$ and $N_m(X)=1+X+\cdots+X^{m-1}$. The proposal was to
substitute $(1+T/\ell_i)\sigma_i$. Since
$\ell_i^{-1}=-1$ in the residue ring, Lean uses the integral lift

$$
F_s(T)=\prod_{i\in s} N_{m_i}\big((1-T)\sigma_i\big),\qquad
C_j=\sum_{g\in R_s} g\,[T^j]F_s(T)\,y_s.
$$

[NormPolynomial](../tau-track/TauTrack/Corners/InertTwists/NormPolynomial.lean) computes the single-factor coefficient
as $(-1)^j\sum_{a<m_i}\binom aj\sigma_i^a$. Its linear term is the
negative of the [normMoment_generator](../tau-track/TauTrack/Corners/InertTwists/NormDerivative.lean). The trace
relation in [HeegnerSystem](../tau-track/TauTrack/Kolyvagin/HeegnerSystem.lean)
says the constant term sends $y_s$ into $p^N A_s$, because the
trace eigenvalue is divisible by $p^N$. Tau Ceti's lifted norm starts
at exponent one. The two sums agree here since $\sigma_i^{m_i}=1$.

To see why the other factors preserve this cancellation, form

$$
I_s=\{u\in\mathbb Z[\Gamma_s]\mid u y_s\in p^N A_s\}.
$$

This is an ideal by [NormAction](../tau-track/TauTrack/Corners/InertTwists/NormAction.lean). In the quotient each
factor is divisible by $T$. Taking their product gives a factor
$T^r$, and the coefficient at $r$ is the product of the linear terms.
The transversal sum respects this congruence. This proves
[normPoint_low](../tau-track/TauTrack/Corners/InertTwists/NormLeading.lean) and [normPoint_leading](../tau-track/TauTrack/Corners/InertTwists/NormLeading.lean).
The norm operators themselves need not vanish in the group ring.

There is no assertion of exact vanishing order $r$ without a test
on $C_r$. In particular [normPoint_factorial](../tau-track/TauTrack/Corners/InertTwists/NormFactorial.lean) gives
$r!\,C_r$ for an ordinary $r$th derivative at zero followed by the
same point action. That reading vanishes modulo $p$ for $r\ge p$.
Extracting the coefficient retains the test.


## 3. Why the next coefficient translates

Fix $i\in s$. Multiplying by the denominator of one geometric sum
gives the polynomial identity

$$
\big((1-T)\sigma_i-1\big)F_s(T)=
\big((1-T)^{m_i}-1\big)
\prod_{h\ne i}N_{m_h}\big((1-T)\sigma_h\big).
$$

Here $\sigma_i^{m_i}=1$. For $0<k<p$, the identity
$k\binom{m_i}{k}=m_i\binom{m_i-1}{k-1}$ makes the first factor's
coefficient zero modulo $p^N$. The remaining product contributes
at least $r-1$ powers of $T$ in the quotient by $I_s$.
Thus [normPoint_step](../tau-track/TauTrack/Corners/InertTwists/NormBoundary.lean) gives

$$
(1-\sigma_i^{-1})C_j=C_{j-1}\qquad(1\le j<r+p-1).
$$

Oddness puts $j=r+1$ in this interval. The derivative point is
invariant modulo $p^N$ under each $\sigma_i$. So each inverse
generator translates the next coefficient by the same fixed step.
By [normPoint_iterate](../tau-track/TauTrack/Corners/InertTwists/NormOrbit.lean),

$$
\sigma_i^{-n} C_{r+1}=C_{r+1}-n C_r.
$$

The return time measures the order of $C_r$ in $A_s/p^N A_s$.
In the deep ring class system, with surjective residual representation,
the Kummer comparison identifies this with the order of $\kappa_s$.
More precisely, write $a(s)=\log_p\operatorname{ord}(\kappa_s)$.
At **every** depth $0\le d\le N$ we have

$$
C_r\in p^d A_s\quad\Longleftrightarrow\quad a(s)\le N-d .
$$

See [ring_norm_depth](../tau-track/TauTrack/Corners/InertTwists/NormKernel.lean) and [ring_norm_difference](../tau-track/TauTrack/Corners/InertTwists/NormKernel.lean).
In particular, knowing the degree of the first allowed term leaves its
$p$-divisibility open. A return time recovers that missing integer.

### The first possible correction

At $J=r+p-1$ there is just one new contribution. Let $P'_{s,i}$ be
[the partial derivative point](../tau-track/TauTrack/Kolyvagin/HeegnerSingular.lean)
formed by omitting the operator at $i$ while keeping $y_s$ and
the transversal at level $s$. Then [normPoint_boundary](../tau-track/TauTrack/Corners/InertTwists/NormPartial.lean) gives

$$
\sigma_i(C_J-C_{J-1})-C_J=
(-1)^{p+r-1}\binom{m_i}{p}P'_{s,i}\pmod{p^N A_s}.
$$

Multiplication by $p$ kills the right side by
[normPoint_boundary_killed](../tau-track/TauTrack/Corners/InertTwists/NormFactorial.lean). It could already be zero.
For $p=r=3$, the cubic coefficient gives the step, the quartic
coefficient moves by it, and the quintic is the first place this
correction can enter. The partial point here still lives upstairs.
Replacing it by the point of the smaller support would require
a separate comparison.

## 4. Reading the localization kernel

Use the [deep system and local descent hypotheses](QUADRATIC-LOWER.md#1-the-sharp-count)
at modulus $p^N$, where $N=m+1$ here denotes the precision exponent.
The kernel tests need finite exclusions, residual surjectivity and
local vanishing of the descent classes. Suppose $s$ maximizes $a$
among supports of size at most $r=|s|$, with $a=a(s)>0$. Write
$\delta=(-1)^{r+1}$ for its sign. The group $J_s^{-\delta}$ consists
of Selmer classes of the opposite sign whose localizations vanish
at every prime of $s$.

Choose any finite list of primes to avoid. For each remaining fresh
prime $i$, put $u=s\cup\{i\}$. For every integer $d\ge 0$, the
following three conditions are equivalent.

1. $p^d J_s^{-\delta}=0$.
2. Every such $u$ has $C_{r+1}(u)\in p^{\max(N-a-d,0)} A_u$.
3. For every such $u$, the action of $\sigma_i^{-1}$ on
   $C_{r+2}(u)$ returns to its starting point after $p^{a+d}$ steps.

These are [strict_norm_test](../tau-track/TauTrack/Corners/InertTwists/NormKernel.lean) and
[strict_period_test](../tau-track/TauTrack/Corners/InertTwists/NormPeriod.lean). The two coefficient indices
differ because the child has size $r+1$. For an even parent, a
single child with $C_{r+1}(u)\notin p^d A_u$, $1\le d\le N$,
already gives the divisor $p^{2\max(N-d+1-a,0)}$ of the size of
the joint localization kernel by [norm_kernel_divisor](../tau-track/TauTrack/Corners/InertTwists/NormKernel.lean).

### When one child determines the group

Let $g=N-a>0$. By [full_period_iff](../tau-track/TauTrack/Corners/InertTwists/PeriodCriterion.lean) and
[full_coefficient_iff](../tau-track/TauTrack/Corners/InertTwists/PeriodCriterion.lean),

$$
\begin{aligned}
&\exists i\text{ fresh with period }p^N\text{ on }C_{r+2}(u)\\
\iff{}&\exists i\text{ fresh with }C_{r+1}(u)\notin p A_u\\
\iff{}&J_s^{-\delta}\simeq(\mathbb Z/p^g\mathbb Z)^2.
\end{aligned}
$$

Why two equal factors? Keep the first prime $i$. Its class
$p^a\kappa_{s+i}$ in the strict group has order $p^g$.
[Strict detection](../tau-track/TauTrack/Corners/InertTwists/StrictRise.lean)
selects a second prime $j$ outside any prescribed finite list.
The supports $s+j$ and $s+i+j$ both attain full order.
[The two localizations](../tau-track/TauTrack/Corners/InertTwists/StrictSplit.lean)
give coordinates, leaving a possible kernel at $s+i+j$.
This joint support has the original parity and has reached the
ceiling, so its opposite strict group vanishes. The resulting
isomorphism in [full_period_split](../tau-track/TauTrack/Corners/InertTwists/PeriodSplit.lean) sends the standard
generators to $p^a\kappa_{s+i}$ and $p^a\kappa_{s+j}$. Conversely,
a group of this form survives multiplication by $p^{g-1}$, so
the period test forces a full child even after finite exclusions.

### A full quartic period

For a triple the translating coefficient has degree four. At exact
depth $m$, failure to return after $p^m$ translations by one inverse
generator forces $P_3=m+1$. The [two positive pairs](TRIPLE-EXCHANGE.md#5-two-pairs-and-the-rational-count)
then give quadratic layer size $p^{2m}$ and rational primary order
$p^{2(m-(P_2-P_1))}$. With $P_2=P_1$ this yields the entire chain
at that prime. See [QuarticTest](../tau-track/TauTrack/Corners/InertTwists/QuarticTest.lean)
and [BeyondTriples](../tau-track/TauTrack/Corners/InertTwists/BeyondTriples.lean).

### A full sextic period

For a quintuple the corresponding coefficient has degree six.
Assume $P_2=P_1$ and $c_4=c_2$ for the positive Selmer exponents.
Then a full period under one inverse generator gives both counts
and the primewise chain. See [the fifth peak](FIFTH-PEAK.md#6-return-to-the-arithmetic)
and [SexticTest](../tau-track/TauTrack/Corners/InertTwists/SexticTest.lean).

## 5. The first possible pair shortfall

Return to the [four families with exact trace depth $m$](QUADRATIC-LOWER.md#1-the-sharp-count).
Put $X_m=\#\text{Ш}(W/K)[p^{m+1}]$ and $P_j=\max_{|s|\le j} a(s)$.
On a **pair** the next coefficient is cubic. If it fails to return
after $p^m$ steps in either direction, then
[ReadySource.quadratic_of_cubic](../tau-track/TauTrack/Corners/InertTwists/NormFamily.lean) gives

$$
X_m=p^{2m}.
$$

The [negative Selmer test](NEGATIVE-SELMER.md) then suffices for
[ReadySource.chain_of_cubic](../tau-track/TauTrack/Corners/InertTwists/NormFamily.lean). This criterion needs a
witness to nonreturn. The coefficient identity alone does not supply it.

**Update.** [Pair exchange](PAIR-EXCHANGE.md) now excludes this
shortfall at every exact depth. The deductions below describe
the constraints that led to the proof.

For the earlier argument suppose $m=3$ and $p^{2(P_2-1)}\nmid X_3$.
[The first possible exception](RAY-TRANSFER.md#the-first-possible-exception)
forces the peak profile $(1,2,3,4)$.
[ReadySource.depth_three_kernel](../tau-track/TauTrack/Corners/InertTwists/DepthThreeKernel.lean) gives more.

* The negative residual group has size indivisible by $p^2$.
  Every pair containing a maximizing singleton has exponent at most
  two. Hence no maximizing pair contains a maximizing singleton.
* For **every** maximizing pair $w$, the fixed strict group
  $J_w^+$ is exactly $(\mathbb Z/p\mathbb Z)^2$. Outside any
  prescribed finite list one can extend $w$ to a triple whose
  quartic coefficient has period $p^4$.

For example, at $p=3$ such a triple would give three distinct readings
of the same support.

| Reading | Consequence under the shortfall hypothesis |
|---|---|
| Conductor derivative acting on $\kappa_s$ | Order $3^3=27$ since $r=3$ |
| Ordinary third derivative at zero | $6C_3$, zero modulo three |
| Coefficient extraction and translation | $C_3$ survives modulo three and $C_4$ has period $3^4=81$ |

This table compares the three operations on a full-order triple.
Such a triple could still occur. The hypothesis that the pair divisor
fails contradicts [the descent](PAIR-EXCHANGE.md#4-removing-readings-in-a-finite-group).
The [trace lattice and exact witnesses](DERIVATIVE-KERNELS.md#3-what-is-still-required)
and the passage to the rational count remain separate inputs.
