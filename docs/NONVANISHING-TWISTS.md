# A nonzero Fricke translation forces an infinite-order trace

For each of 17a1, 73a1, 89b1 and 113a1 let $N$ be the level and $E$ the
original curve. Take **any** prime $q\equiv3\bmod4$ for which $N$ is a
nonsquare modulo $q$. Let $W=E^{-q}$ in any integral presentation
$t^2-4n=-q$. Then $\mathrm{Ш}(W/\mathbb Q)$ is **finite of odd order**.
Its precise order is still open in general.

[FourNonvanishing](../tau-track/TauTrack/Corners/InertTwists/FourNonvanishing.lean)
has the four entry points `nonvanishing17`, `nonvanishing73`,
`nonvanishing89` and `nonvanishing113`. Apply `.finite` to get finiteness,
`.towers` for the points or `.linear_level` for the sharper [odd Selmer comparison](ODD-TRACES.md).
The common progression is needed only to apply all four simultaneously.

For arbitrarily large prime absolute discriminants we construct an
imaginary quadratic $K$ with a complete source and **undoubled** trace
$y_K$ of infinite order. The resulting conclusions over $K$ and $\mathbb Q$ are

$$
\operatorname{rank} W(K)=1,\qquad y_K=2P_K,\qquad
\frac{\widehat h(y_K)}{\operatorname{Reg}(W/K)}=4b_K^2,\qquad
\#\mathrm{Ш}(W/\mathbb Q)\mid b_K^2,\qquad b_K\text{ odd}.
$$

The original rational rank remains zero. The extra factor of two in the
[complete system](CONJUGATION-TWISTS.md#2-three-signs-and-a-trace)
makes its bottom point $2y_K=4P_K$. It plays no part in the definition
of the height above.

## 1. Changing the auxiliary field

The earlier common tower split both $N$ and $q$. For nonvanishing we keep
$N$ split and take $q$ **inert**. For a product $M$ of eligible levels,
choose an arbitrarily large prime $r$ with

$$
r\equiv-1\pmod{4M},\qquad r\equiv1\pmod q,\qquad r>4M^2 .
$$

The Chinese remainder theorem and Dirichlet supply $r$. The discriminant
$-r$ is a square modulo the level primes and is $-1$ modulo $q$.
The size bound separates the two level classes. Gauss genus theory gives
odd class number $h$ for $K$ of discriminant $-r$.
[InertAux](../tau-track/TauTrack/Corners/InertTwists/InertAux.lean)
transports this parity to the order of the conductor-one Galois group
using the ring class Artin isomorphism.

## 2. Taking half without dividing an arbitrary point

Work first on $E$. Write $P$ for the ordinary Hilbert class trace of the
conductor-one CM point. In $K[q]$ divide the conductor-$q$ orbit into two
sums $R,S$ according as the automorphism fixes or negates $\sqrt{-q}$.
The opposite level prime's Artin class interchanges the two halves.
The relative ring class group has order $q+1$, so either half contains
$n=h(q+1)/2$ terms. Inertness gives the ordinary Hecke relation

$$
R+S=a_qP,\qquad \Psi(R-S)=y_K ,
$$

where $\Psi$ is the twisting isomorphism over the field containing the
root. The second equality is [the genus sum](../tau-track/TauTrack/Corners/InertTwists/TwistedOrbit.lean).
The traces in these formulas are sums, with no division by the orbit size.

Set $k=a_q/2$, integral by the point counts below. Then
$U=R-kP$ satisfies $2U=R-S$. The root-preserving automorphisms fix $U$.
A root-reversing automorphism takes $U$ to $S-kP=-U$. This is the exact
Galois action that descends $\Psi(U)$ to $P_K\in W(K)$.
See [HalfOrbit](../tau-track/TauTrack/Corners/InertTwists/HalfOrbit.lean),
[GenusHalf](../tau-track/TauTrack/Corners/InertTwists/GenusHalf.lean)
and [InertTrace](../tau-track/TauTrack/Corners/InertTwists/InertTrace.lean).

## 3. Keeping the cusp translation

Let $T$ be the rational translation in the Fricke formula and $c$ complex
conjugation. Inversion reindexes the class group, and the additional Artin
translate interchanges the halves. [FrickeTrace](../tau-track/TauTrack/Corners/InertTwists/FrickeTrace.lean)
keeps the translation on every term. Consequently

$$
cP=-P+hT,\qquad cR=-S+nT.
$$

Subtracting $U$ from $cU$ cancels the unknown CM point by the Hecke relation.
The [exact difference](../tau-track/TauTrack/Corners/InertTwists/TraceDefect.lean)
is

$$
\boxed{cU-U=(n-kh)T=h\,\frac{q+1-a_q}{2}\,T
             =h\,\frac{\#E(\mathbb F_q)}2\,T.}
$$

The factor of one half is decisive. Multiplication by the full point count
would kill the translation.

| Level | Order of $T$ | $\#E(\mathbb F_q)$ | $cU-U$ |
|---|---:|---|---|
| 17 | 4 | $4\bmod8$ | $2T$ |
| 73, 89, 113 | 2 | $2\bmod4$ | $T$ |

[TraceCusp](../tau-track/TauTrack/Corners/InertTwists/TraceCusp.lean)
uses the order-four point $(7,-21)$ and the three order-two shifts.
For the Neumann–Setzer model put $u=4j+1$.
[FrobFour](../tau-track/TauTrack/Corners/InertTwists/FrobFour.lean)
uses $Y^2=X((X-u)^2+64)$. There is a single nonzero rational point killed
by two since $-1$ is nonsquare. A half of it would force $X^2=u^2+64$.
This proves the congruence even for a composite value of $u^2+64$ that
is nonsquare modulo $q$. At 17 the completed cubic factors as
$(4x-11)((x+1)^2+4)$. The [duplication identity](../tau-track/TauTrack/Corners/InertTwists/FrobEight.lean)
makes $4x(2Q)-11$ a square when $2Q$ is affine. A half of $(7,-21)$
would make 17 a square. The extra factor of two in the point count is
exactly matched by the extra factor in the cusp order.

## 4. Why torsion cannot account for the difference

[TraceInertia](../tau-track/TauTrack/Corners/InertTwists/TraceInertia.lean)
uses good reduction of $E$ and the ramification of $\sqrt{-q}$ over $K$.
An inertia element fixes prime-to-$q$ torsion on $E$ and negates the root.
On the twist this forces every prime-to-$q$ torsion point over $K$ to be
killed by two. Residual surjectivity at $q$ excludes $q$-primary torsion.

If $y_K$ were torsion, $P_K$ would be torsion. Thus $2U=0$ and the sign
in its Galois action disappears. Now $U\in E(K)[2]$.
[TraceTwo](../tau-track/TauTrack/Corners/InertTwists/TraceTwo.lean)
shows every such point is fixed by conjugation. The other two roots
require $i$, impossible for this quadratic discriminant. This contradicts
the nonzero difference in the table.

The same mechanism gives **exact divisibility by two modulo torsion**.
For $Q\in W(K)$ take the difference under reflection of its untwist.
This additive map vanishes on torsion. The difference still transforms by
the quadratic character, so whenever it is torsion it is killed by two.
If $P_K=2Q+S$ with $S$ torsion, the difference of $Q$ would have order four.
[TracePrimitive](../tau-track/TauTrack/Corners/InertTwists/TracePrimitive.lean)
combines this contradiction with the [rank-one height calculation](HEIGHT-TWISTS.md#1-a-square-for-every-trace).

## 5. What remains for strong BSD

[CuspTest](../tau-track/TauTrack/Corners/InertTwists/CuspTest.lean)
packages the point counts. [TraceNonvanishing](../tau-track/TauTrack/Corners/InertTwists/TraceNonvanishing.lean)
applies the existing Kolyvagin bounds to a coordinate $2b_K$. They give
finiteness and order dividing $4b_K^2$. Triviality of $\mathrm{Ш}[2]$
removes the four. [NonzeroTower](../tau-track/TauTrack/Corners/InertTwists/NonzeroTower.lean)
supplies arbitrarily many such fields. For every prime $q\equiv159\bmod49922948$
the theorem `four_nonvanishing` gives the same field and embedding for
all four curves. The four odd indices need not agree.

Let $B=A/2$ be the signed half-amplitude. Write $b=b_K$ for one of the
indices just constructed. The order bound kills the whole rational Ш
by $b^2$. Every odd multiplication map on $W(\mathbb Q)$ is surjective
because that group has order two. The Kummer sequence therefore gives

$$
\operatorname{Sel}_m(W/\mathbb Q)\simeq\mathrm{Ш}(W/\mathbb Q)
\qquad(m\text{ odd},\ b^2\mid m).
$$

[TraceSelmer](../tau-track/TauTrack/Corners/InertTwists/TraceSelmer.lean)
proves the group isomorphism and the single-level test

$$
\text{strong BSD for } W
\ \Longleftrightarrow\
\#\operatorname{Sel}_{b^2}(W/\mathbb Q)=B^2.
$$

The [exponent bound](ODD-TRACES.md) now gives the same equivalence at level $|b|$.
Any supplied Siegel–metaplectic datum matches exactly under the same test.
The proof is existential. It gives no numerical evaluation of $b$ or the
Selmer order. Twisted-level realization of the datum is a separate question.

There is also a way to combine fields. In the notation of
[HeightTwists](HEIGHT-TWISTS.md), the full trace-coordinate subgroup $I$
contains $2b$ with $b$ odd. If $2^k z\in I$, Bézout for $b$ and $2^k$
gives $2z\in I$. With $J$ the normalized height subgroup and $C=B^2$,

$$
(\exists k\ge0,\ 4^k C\in J)\quad\Longleftrightarrow\quad 4C\in J .
$$

[TraceStability](../tau-track/TauTrack/Corners/InertTwists/TraceStability.lean)
also proves `simultaneous_finite_sha` for unbounded common prime twists.
The inclusion $4C\in J$ is still open. The next trace problem is to remove
excess **odd** valuations by varying the auxiliary field. Even with that
upper bound one needs the reverse Selmer divisibilities at primes of $B$.

[One derivative and two localizations](DERIVATIVE-LOWER.md) now give
a sufficient criterion for the lower divisibility. The primitive
derivative and its local condition remain to be supplied.

## Verification and attribution

After the [height modules](HEIGHT-TWISTS.md#verification), build one
`TauTrack.Corners.InertTwists` module per capped Lake invocation in this order.

```
HalfOrbit FrickeTrace TraceCusp TraceTwo TraceInertia InertAux FrobFour FrobEight
GenusHalf InertTrace TraceDefect TracePrimitive CuspTest TraceNonvanishing
NonzeroTower TraceSelmer FourNonvanishing TraceStability ThetaMinimum TernaryShell
```

Run `lake env lean ../scripts/check-nonvanishing-twists.lean` under the same
8 GB cap from `tau-track/`. The audit covers 1,939 declarations in 100 application
modules and 1,323 in 21 embedding modules. Separate `#print axioms` checks
passed for 479 public application theorems. Only `propext`, `Classical.choice`
and `Quot.sound` occurred.

The argument uses the workshop's HeegnerBridge, HeegnerDenom, KolyvaginDeep
and Gross prime-discriminant results, Tau Ceti's class field theory and
Mathlib. The tangent calculation follows Silverman's group law (III.2).
No external Lean code was imported. The [shifted theta boundary](THETA-BOUNDARY.md)
is an independent parallel result.
