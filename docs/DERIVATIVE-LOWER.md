# A square lower bound from one Kolyvagin derivative

For the [four families](NONVANISHING-TWISTS.md), write $N$ for the
conductor of 17a1, 73a1, 89b1 or 113a1. Take $q$ prime, $q\equiv3\bmod4$
with $N$ a nonsquare modulo $q$. Let $W=E^{-q}$, $B=A/2$ the signed
half-amplitude, $S=\mathrm{Ш}(W/\mathbb Q)$ and $I$ the
[trace lattice](ODD-TRACES.md). Fix an odd prime $p$ and a depth $m+1$.

The useful surprise is that **one** suitable derivative supplies **two**
factors of $p^m$. The proof chooses a second prime, uses reciprocity to
control its derivative, and separates the classes by localizing at the
first prime. Existence of the first derivative with the required properties
is open. The result is a sufficient criterion for all four families.

## 1. The three tests

Choose an eligible imaginary quadratic field $K$ with $q$ unramified,
a complete source $D$, an embedding and an admissible Kolyvagin prime
$\ell$ of depth $m+1$ outside the excluded set. Use the doubled tower,
whose bottom point is $2Y$ for $Y=D.\mathrm{basePoint}$. Put
$x=\kappa_{\{\ell\}}\in H^1(K,W[p^{m+1}])$.

| Input in [SingletonInput](../tau-track/TauTrack/Corners/InertTwists/SingletonInput.lean) | Meaning |
| --- | --- |
| `ht` | $Y\notin p^{m+1}W(K)$. Doubling preserves this at odd $p$. |
| `hpnt` | The singleton derivative point of the doubled tower is outside $pW(K[\ell])$ in its own ring class field. |
| `hloc` | $p\,\mathrm{loc}_{\ell}x=0$ in local cohomology. |

The source and prime must work **together**. The residual surjectivity
argument is already available as `LocalFamily.image`. The last test
concerns the full localization, including its unramified part. Calling
the last two conditions `StrictPrimitive` is local terminology here.
There is now an automatic case. If $Y\in p^m W(K)$, the
[local order identity](DERIVATIVE-KERNELS.md#the-local-order-identity)
supplies `hloc` at every singleton. At exact trace depth use
`ReadySource.singleton_of_exact`. For $m>0$, one such primitive
singleton then gives infinitely many more by
[repetition](DERIVATIVE-KERNELS.md#one-increase-and-its-repetitions).
Primitivity at an arbitrary higher index leaves the singleton question open.

The point test extends through the tower. For **every finite index** $s$
of the depth-$m+1$ system, `ring_primitive_iff` proves

$$
p^m\kappa_s\ne0
\quad\Longleftrightarrow\quad
P_s\notin pW(K[s]).
$$

Here $P_s$ is the actual derivative point. In
[DerivativePoint](../tau-track/TauTrack/Corners/InertTwists/DerivativePoint.lean),
if the descent cocycle is a coboundary, subtract its torsion witness
from a division point. The result is fixed by the subgroup defining the
level field, so the division already exists there. Conversely such a
division trivializes the class. Compatibility of the classes between
depths $m+1$ and one, and injectivity on cohomology from the absence of
$p$-torsion, give the displayed test.

## 2. Where the square comes from

Work at depth $m+1$ over $K$. Write $z=\kappa_\varnothing$.
By the first two tests, $z$ is nonzero and $x$ has order $p^{m+1}$.

1. **Choose the second prime.** Conjugation acts by $-1$ on $z$ and
   by $+1$ on $x$. The simultaneous Chebotarev theorem preserves both
   orders at a prime $r$ avoiding $\ell$ and the bad set.
   Put $y=\kappa_{\{r\}}$. The finite–singular inequality applied to
   $z$ gives a nonzero singular image of $y$ at $r$. See
   [RingSingleton](../tau-track/TauTrack/Corners/InertTwists/RingSingleton.lean)
   and [DerivativeLower](../tau-track/TauTrack/Corners/InertTwists/DerivativeLower.lean).
2. **Use reciprocity in both directions.** The classes satisfy the
   Selmer condition away from their respective primes. The two local
   pairings sum to zero. At $r$ the unramified $x$ has full order in
   the positive eigenspace, so its pairing with $y$ is nonzero.
   At $\ell$ the third test kills the pairing by $p$, hence this holds
   at $r$ too. Local duality forces $py$ into the unramified subgroup
   at $r$. Back at $\ell$, $y$ is unramified and has full order there.
   Indeed a shorter element of that cyclic eigenspace would be a
   multiple of $p$ and would pair trivially with $x$.
   See [SingletonLocal](../tau-track/TauTrack/Corners/InertTwists/SingletonLocal.lean)
   and [CrossPairing](../tau-track/TauTrack/Corners/InertTwists/CrossPairing.lean).
3. **Descend.** Both $px$ and $py$ now satisfy every Selmer condition
   and are fixed by conjugation. Drop one level and descend to rational
   classes $a,b$ at level $p^m$. For odd moduli, fixed cohomology
   descends through a quadratic extension. The local conditions descend
   too, since the obstruction dies under restriction and corestriction
   multiplies by a local degree dividing two. See
   [FixedDescent](../tau-track/TauTrack/Corners/InertTwists/FixedDescent.lean)
   and [FixedSelmer](../tau-track/TauTrack/Corners/InertTwists/FixedSelmer.lean).
4. **Count.** Restrict the rational Selmer group to $K$, include
   coefficients into $W[p^{m+1}]$, then localize at $\ell$.
   The kernel contains $a$, whose image before localization is $px$
   of order $p^m$. The image contains the localization of $py$, also
   of order $p^m$. Multiplying the kernel and image orders proves

$$
p^{2m}\mid\#\operatorname{Sel}_{p^m}(W/\mathbb Q).
$$

[TwoClasses](../tau-track/TauTrack/Corners/InertTwists/TwoClasses.lean)
does this count. [SingletonLower](../tau-track/TauTrack/Corners/InertTwists/SingletonLower.lean)
assembles the local argument. With the existing upper bound from $Y$,
`SingletonInput.exact_primary` gives equality and
$\#S[p^\infty]=p^{2m}$, with paired cyclic factors.

## 3. Returning to the Gross square

In [LowerMatching](../tau-track/TauTrack/Corners/InertTwists/LowerMatching.lean),
`FirstDerivatives` asks for the three tests at each $p\mid |B|$ with
$m=v_p(|B|)$. The field and prime may vary with $p$.
`FirstDerivatives.lower` gives $B^2\mid\#\operatorname{Sel}_{|B|}$
before any assumption that $2B\in I$.

Take any nonzero $u\in I$ from the nonvanishing construction. For the
remaining odd primes dividing $u$ but outside $B$, ask only for an
eligible trace outside $pW(K)$. These finitely many requirements and
`FirstDerivatives` imply $2B\in I$, strong BSD and matching for every
supplied Siegel–metaplectic datum by `TraceResult.strong_of_singletons`.
This leaves the existence of the witnesses and the construction of
such a datum as separate questions.

## 4. Why higher indices matter

[SingletonExponent](../tau-track/TauTrack/Corners/InertTwists/SingletonExponent.lean)
shows that the first descended class alone forces $p^m\mid\exp S$.
At the Gross primes this yields $|B|\mid\exp S$. With $2B\in I$ the
[opposite divisibility](ODD-TRACES.md) gives $\exp S=|B|$.

For example, at $m=2$ the groups $(\mathbb Z/p^2)^2$ and
$(\mathbb Z/p)^4$ both have order $p^4$ and paired factors. The latter
has exponent $p$, ruling out the singleton input. This is a group
example, with no assertion that a particular twist realizes it.
A general argument should allow several pairs of lengths $d_i$ with
$\sum d_i=m$. [The successive kernel argument](DERIVATIVE-KERNELS.md)
proves this recursion for a chain of higher derivatives with specified
local orders. The new criterion allows several shorter pairs. Its
arithmetic hypotheses remain open.

## Verification and sources

The arguments use the workshop's [Kolyvagin](../tau-track/TauTrack/Kolyvagin/Main.lean)
and [KolyvaginDeep](../tau-track/TauTrack/KolyvaginDeep/Main.lean)
developments, including the simultaneous Chebotarev theorem, local
duality and the ring class construction, together with Tau Ceti and
Mathlib. The private transport and integral model helpers adapt the
corresponding workshop proofs. The arithmetic method is due to Kolyvagin.

From `tau-track/` build `TauTrack.Corners.InertTwists.SingletonExponent`
and run `lake env lean ../scripts/check-derivative-lower.lean` with the
workshop memory cap after building the earlier review modules. The
audit covers 2,163 declarations across 124 application modules and
1,323 across 21 embedding modules, including private declarations.
Separate `#print axioms` checks covered 545 public application theorems.
Only `propext`, `Classical.choice` and `Quot.sound` occurred.
