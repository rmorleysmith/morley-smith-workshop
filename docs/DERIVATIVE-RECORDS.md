# How fast can derivative orders grow?

The local duality calculation works for both conjugation signs. This
gives two useful conclusions. **A later odd jump cannot exceed the
first singleton jump**, even without any chosen chain. Along one
maximizing walk **the successive gains never increase**.

Use the [global exchange setup](GLOBAL-EXCHANGE.md). Fix the modulus
$p^{m+1}$, the ring class system, odd $p$, surjective residual image,
finite exclusions and the local descent hypotheses. Write $a(s)$ for
the order exponent of $\kappa_s$, $P_n$ for the largest exponent through
size $n$, and $J_s$ for the rational kernel at depth $m$. Even supports
have negative sign, odd supports positive sign. A strict record $w$ of
size $n+1$ has $a(w)=P_{n+1}>P_n$.

## 1. Transporting a gain

Let $s\subseteq w$ have the opposite sign to $w$. Suppose
$a(s)=A>0$ and all local exponents of $\kappa_w$ on $w$ are at most
$B\ge A$. Then for a prime $r$ outside $w$ and any given finite list,

$$
a(s+r)\ \ge\ A+\max(0,a(w)-B).
$$

[compress_rise](../tau-track/TauTrack/Corners/InertTwists/CompressRise.lean)
proves this without assuming either support is maximal. To see the
mechanism, choose $r$ detecting both classes at full order. Put
$x=p^{B-A}\kappa_w$, $y=\kappa_{s+r}$. In the interesting case
$a(w)>B$, the order exponent of $x$ is $C=A+a(w)-B$.

If $y$ falls short of $C$, lower both classes to depth $C$. Pair
$p^{A-1}x$ with $y$. At $r$, $x$ has full local order and the singular
part of $y$ has exponent $A$. The term is nonzero by the signed local
duality law. Every term on $w$ vanishes since the first argument is
killed by $p$ and the second is locally divisible by $p$. This
contradicts reciprocity. See
[SignedRise](../tau-track/TauTrack/Corners/InertTwists/SignedRise.lean),
[RiseTerm](../tau-track/TauTrack/Corners/InertTwists/RiseTerm.lean)
and [RisePrime](../tau-track/TauTrack/Corners/InertTwists/RisePrime.lean).

For a record take $B=P_n$ by deleting one prime. Whenever $s$ is a
positive maximum at its size $j$, we obtain

$$
P_{n+1}-P_n\le P_{j+1}-P_j.
$$

For every odd record the empty support works if $a(\varnothing)>0$.
This proves [odd_le_first](../tau-track/TauTrack/Corners/InertTwists/JumpProfile.lean).
In particular, if the singleton level is flat, every strict increase
must occur at an even size.

## 2. The shape of a maximizing walk

Let $s_i$ be the even supports on a maximizing walk from the empty
support, with $|s_i|=2i$ and positive bottom order. The odd child on
the chosen path attains $P_{2i+1}=P_{2i+2}$. All earlier $s_j$ are
contained in that child. Applying §1 gives

$$
d_i=P_{2i+2}-P_{2i},\qquad d_0\ge d_1\ge d_2\ge\cdots\ge0.
$$

This is [walk_antitone](../tau-track/TauTrack/Corners/InertTwists/JumpProfile.lean).
At exact trace depth $a(\varnothing)=1$, if any derivative has full
order then the positive $d_i$ form a partition of $m$. A zero gain
before reaching full order would force all later gains to be zero.
Thus at most $m$ pairs suffice. For $m>0$,
[early_primitive](../tau-track/TauTrack/Corners/InertTwists/EarlyPrimitive.lean)
gives a primitive derivative **at size $2m-1$**, avoiding the specified
finite set, given a primitive witness at $u$ and the exchange criterion
below $|u|$. This bounds the output support. It does not shorten the
range of the input criterion automatically.

For a sharp walk put $K_i=|J_{s_i}|$. The even kernel sizes satisfy the
exact log-convexity identity

$$
K_i K_{i+2}=p^{2(d_i-d_{i+1})}K_{i+1}^2.
$$

In particular the middle size is a geometric mean precisely when
successive gains agree. Within each pair the one-prime kernel is
always the geometric mean. These are different statements.
See [kernel_log_convex](../tau-track/TauTrack/Corners/InertTwists/KernelMeans.lean).

## 3. Two witnesses from one record

For a strict record $w$, suppose some smaller opposite-sign subset
has a nonzero derivative. Maximize its exponent over such subsets.
Call the maximizing subset $s$. Its exponent bounds every localization
on $w$ by deletion. In §1 we can now take $B=A=a(s)$. This forces
$a(s+r)\ge a(w)$, hence $|s|=|w|-1$ by strictness. Write $w=s+i$.
At the common primes the new class has local exponent at most $P_n$.
The nonzero pairing at $r$ therefore has to be balanced at $i$.
Both cross localizations have full order.

[inside_rise](../tau-track/TauTrack/Corners/InertTwists/InsideRise.lean)
and [record_pair](../tau-track/TauTrack/Corners/InertTwists/RecordPair.lean)
make this argument for **either sign**. Write $d=P_{n+1}-P_n$ and
assume $P_n>0$.

* For odd $w$, the positive bottom exponent supplies the required
  subset. The two scaled derivatives descend to rational classes.
  [odd_record_lower](../tau-track/TauTrack/Corners/InertTwists/OddRecord.lean)
  gives $p^{2d}|J_{w+r}|\mid |J_{w-i}|$. There is no global exchange
  criterion in this divisibility.
* For even $w$ with a surviving odd subset,
  [even_record_lower](../tau-track/TauTrack/Corners/InertTwists/EvenRecord.lean)
  gives $p^{2e}\mid |S^-[p^e]|$ for every $1\le e\le d$, where
  $S^-$ is the negative part of the Selmer group over $K$ at depth
  $m+1$. This uses the same two indices before any rational descent.

Consequently if $p^2\nmid |S^-[p]|$, a strict even record must have
**every odd derivative on every proper subset equal to zero**. Each
deletion then vanishes, so the entire record lies in Selmer and is zero
locally at all its supporting primes. This strengthens the earlier
result for a scaled multiple. See
[silent_record](../tau-track/TauTrack/Corners/InertTwists/SilentRecord.lean).

### The first positive trace depth

[ReadySource.exact_or_negative](../tau-track/TauTrack/Corners/InertTwists/RecordSource.lean)
applies uniformly to the four twist families. Assume a complete source,
the local family, $q$ unramified, odd $p$, surjective residual image,
trace valuation one and a primitive derivative on any support $u$.
At least one of the following holds.

1. The rational $p$-Selmer group and primary Ш both have order $p^2$
   and primary Ш has the paired structure.
2. $p^2$ divides the size of the negative Selmer layer killed by $p$.
3. There is an even record of order $p^2$ of size at most $|u|$ with
   every smaller order at most $p$. All its odd subderivatives vanish.
   The record itself is Selmer and vanishes at every prime of its support.

Indeed [first_rise](../tau-track/TauTrack/Corners/InertTwists/FirstRise.lean)
takes the earliest rise. An odd first rise forces a primitive singleton,
which already suffices by the earlier descent theorem. The alternatives
need not be exclusive. The theorem requires no exchange criterion.
Producing the primitive witness and excluding both negative alternatives
remain open in general. In particular, rank one over $K$ alone does not
exclude extra negative Selmer classes.

The [exceptional support argument](SILENT-DERIVATIVES.md) now
determines the rational exponent from the singletons and locates a
minimal exceptional subset inside the given witness. It explains
what all the primes of that subset have to do to Kummer classes.

## 4. The arithmetic–harmonic iteration

On a sharp pair let $x,y$ denote the two endpoint kernel sizes, and
$z$ the one-prime kernel size. Write $a=p^d$. Then $x=az$, $y=z/a$.
For arithmetic mean $A$, harmonic mean $H$ and root mean square $R$ of
$x,y$, [kernel_means](../tau-track/TauTrack/Corners/InertTwists/KernelMeans.lean)
gives

$$
AH=z^2,\qquad R^2+z^2=2A^2.
$$

The geometric mean is preserved by replacing the endpoints by their
arithmetic and harmonic means. Repeat this replacement from
$(X_0,Y_0)=(x,y)$. Both entries converge to $z$.
[kernel_iteration](../tau-track/TauTrack/Corners/InertTwists/MeanIteration.lean)
gives the exact formula

$$
\frac{X_j-z}{X_j+z}
=\left(\frac{p^d-1}{p^d+1}\right)^{2^j}.
$$

The error in this coordinate squares at each step, independent of the
starting size. For $729,9$ the first update gives $369$ and $729/41$,
whose product is $81^2$. The iteration is on real numbers. Its intermediate
values need not be subgroup sizes.

## 5. From class numbers to Gross squares

The original Math corpus script **PythonAndVisualizations/lfunctions.py**
checks special values against class-number targets and counts the
hexagonal norm representations. Its second argument generalizes directly.
For a negative fundamental discriminant $D$, sum the representations of
$n>0$ over **all** reduced primitive positive binary forms, once per proper
class. Divide by the unit count $w_D$. The comparison is

$$
\frac{1}{w_D}\sum_{[Q]}r_Q(n)=
r_D(n)=\sum_{d\mid n}\chi_D(d).
$$

For $D=-3,-4$ the proper stabilizers have sizes 6 and 4. For fundamental
$D<-4$ the size is 2. See
[GrossGenus](../tau-track/TauTrack/GrossZagier/GrossGenus.lean)
and [KleinOrbitalBocherer](../tau-track/TauTrack/GrossZagier/KleinOrbitalBocherer.lean).
These weights explain the division in the norm count. The kernel
exponents $6,4,2$ in the [example](GLOBAL-EXCHANGE.md#1-two-different-midpoint-laws)
come from trace depth 3 and a gain of 2. In the four-family checks below,
the quadratic unit count is always 2. No identification of the exponents
with automorphism counts follows.

For $D=-q<-4$ prime discriminant inert at $N$, and $1\le j<N$, the
[prime-discriminant Gross formula](../tau-track/TauTrack/GrossPrime/PrimeD.lean)
uses the same coefficients in

$$
G_j=h(D)r_D(j)+\sum_{1\le k<jq/N}r_D(k)r_D(jq-Nk).
$$

The [exact checker](../scripts/check-class-projections.py) uses the
18 December side calculation *Gross projections and Euler coefficients*.
It verifies the integer projection on every independent matrix entry
of the tabulated quaternary shells $R_j$. With $\phi_i=w_i\psi_i$,
where $w_i$ is the quaternionic half-unit count, the certificate is

$$
\sum_j\lambda_jR_j=2\phi\phi^{\mathsf T}.
$$

Hence for $c_i=e_i/(2w_i)$ the projected quadratic form is
$(c^{\mathsf T}\phi)^2=B^2$. The checker compares $\sum_j\lambda_jG_j$
against the independent ternary counts for $B$. This tests the
coefficient route all the way to the square. It loses the global sign.

| $D$ | $h(D)$ | $B_{17}$ | $B_{73}$ | $B_{89}$ | $B_{113}$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| −379 | 3 | 1 | 3 | −1 | −3 |
| −431 | 21 | −1 | −3 | 1 | 3 |

**[script]** The run through $q\le3000$ checked 217 prime discriminants
with $q>3$ and $q\equiv3\bmod4$, 115 symmetric matrix entries and
441 eligible pairs at levels 17, 73, 89 and 113 (110, 115, 109 and 107
respectively). The checker also calibrates $-3,-4,-7,-23$ at 96
coefficients. Dirichlet's finite character sum for $h(D)$, Gauss
reduction and PARI's class number agree. The finite comparisons supply
no new Selmer witnesses. A remaining question is how to retain sign
and localization data in the passage to the projected square.

Run from the workshop root with the Math virtual environment and the
4 GB cap.

~~~sh
systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 \
  ~/Math/.venv/bin/python -I scripts/check-class-projections.py
~~~

For the Lean audit see [verification](DERIVATIVE-KERNELS.md#verification-and-sources).
The signed local proof adapts the workshop's Kolyvagin coefficient
descent and local Tate duality calculations. The numerical formula uses
Gross (1987), Proposition 6.4, in the workshop conventions.
