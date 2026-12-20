# What happens if the secondary class vanishes?

[Secondary descent](SECONDARY-DESCENT.md) · [Split auxiliary fields](../tau-track/TauTrack/Corners/InertTwists/Auxiliary.lean) · [Definite comparison](FIRST-RECIPROCITY.md) · [Ledger](STRUCTURES.md) §§1.462–1.465, 1.474–1.476

Work on the Heegner side with $W$ over a split auxiliary field
$K=\mathbb Q(\sqrt{-r_0})$. Write $s$ for a nonempty support of
depth-$N$ Kolyvagin primes, $r=|s|$, $A_s=W(K[s])$ and $1\le d\le N$.
Here $N$ denotes precision. The curve conductor will be denoted by $N_0$.
Write $\Gamma_s=\operatorname{Gal}(K[s]/K)$, let $G_s$ be the conductor
subgroup, and let $R$ represent $\Gamma_s/G_s$. Put $T_R=\sum_{g\in R}g$.
The coefficient $C_k$ of the deformed norm **already includes** one $T_R$.

## 1. Primitive or secondary

For the deep system assume the quadratic and discriminant hypotheses,
odd $p$, surjective residual representation and the ring class Heegner
points of [`primitive_or_secondary`](../tau-track/TauTrack/Corners/InertTwists/NormUnitClass.lean).
At $d=1$ there are precisely two cases.

* $C_r\notin pA_s$. The usual derivative point is primitive, since its
  signed residue is $C_r$.
* $C_r\in pA_s$. The secondary class $\eta_s$ is defined. It may be zero.

The same alternative at $p^d$ tests divisibility at that depth. The
second case gives $\eta_s\in H^1(K,W[p^d])$ and the exact criterion

$$\eta_s\ne0 \quad\Longleftrightarrow\quad
 P=T_R C_{r+1}\notin p^dA_s.$$

[`ReadySource.secondary_doubled`](../tau-track/TauTrack/Corners/InertTwists/NormUnitTower.lean) carries this
to the complete twisted source when $p\nmid h_K$. Membership in the original Selmer group
still requires [the local tests](SECONDARY-DESCENT.md#4-a-test-entirely-at-the-original-level).

## 2. A fresh prime sees the entire order

[`SecondTrace.fresh` and `twice_nonzero_iff_fresh`](../tau-track/TauTrack/Corners/InertTwists/NormUnitFresh.lean)
allow any finite extra set of primes to be excluded, in addition to
the finite bad set and the support. Under leading vanishing, some
fresh depth-$d$ Kolyvagin prime $i$ splits at the required ring class
level and gives a local representative $P_i$ over $K_{w_i}$.
Simultaneously for every $e\ge0$,

$$p^e\eta_s=0\quad\Longleftrightarrow\quad
 p^e\overline{P_i}\in p^d\widetilde W(k_{w_i}).$$

Thus a **single supplied** good fresh witness of nondivisibility suffices,
and one exists whenever $P$ survives. This gives a finite test per prime.
No search bound or nonvanishing follows from the equivalence. No condition
on $h_K$ is needed. At a conductor prime there is a different mechanism.
When $p\nmid h_K$, [`detect_at`](../tau-track/TauTrack/Corners/InertTwists/NormUnitDetector.lean) uses the
reduction of $u$ with $p^du=C_r$. If it survives modulo $p^{N-d}$ in
the reduction image of the level points, this certifies a nonzero **obstruction**
to the local Kummer condition. Such a class cannot serve as an ordinary
Selmer witness.

## 3. Exactly when the class number can be cancelled

[`card_deep`](../tau-track/TauTrack/Corners/InertTwists/NormUnitClass.lean) proves
$|R|=[\Gamma_s:G_s]=|\mathrm{Cl}(\mathcal O_K)|=h_K$.
If $p\nmid h_K$, raising representatives to $p^N$ permutes the quotient.
Let $Q$ be the raw coefficient of degree $r+1$, before any trace.
[NormUnit](../tau-track/TauTrack/Corners/InertTwists/NormUnit.lean) proves, under leading vanishing,

$$P\equiv h_K\,T_{R^{p^N}}Q\pmod {p^dA_s}.$$

This single powered trace is already invariant modulo $p^d$. Testing
its divisibility is equivalent to testing $P$. One cannot in general
replace the powered representatives in this formula by arbitrary ones.

[`PrimeModel.exists_tower`](../tau-track/TauTrack/Corners/InertTwists/TwistedDescent.lean) supplies arbitrarily
large split auxiliary fields. Its conclusion has no class-number clause.
For a given $q$ try primes $r_0>4M^2$, $r_0\equiv-1\bmod 4M$ with
$M=N_0q$, then check $p\nmid h(-r_0)$ separately.
[`splitAuxiliary_of_dvd`](../tau-track/TauTrack/Corners/InertTwists/Auxiliary.lean) gives the splitting criterion.
Here are finite examples at $N_0=17$, checked outside Lean by
[PARI and a separate reduced-form count](../scripts/check-derived-pairs.py).

| $q$ | $p$ | $r_0$ | $h(-r_0)$ | $p\mid h(-r_0)$ |
|---:|---:|---:|---:|:---:|
|139|3|22457951|9221|no|
|167|3|32296463|5455|no|
|199|3|45873479|5863|no|
|227|5|59691011|3591|no|
|283|3|92717591|10165|no|

In particular $h(-199)=9$ on the definite side and $h(-45873479)=5863$
on this split side. The class numbers answer different questions.

## 4. The shift at three and beyond

At full precision the regular recurrence reaches offset $p-2$.
At three only $C_{r+1}\mapsto C_r$ is guaranteed. At the next step
[the boundary identity](../tau-track/TauTrack/Corners/InertTwists/NormPartial.lean) reads

$$
\sigma_i(C_{r+2}-C_{r+1})-C_{r+2}
 \equiv (-1)^r\binom{m_i}{3}\,D_{s\setminus i}y_s^{\rm tr}
 \pmod {3^N A_s}.
$$

The partial derivative still lives at the same level. The error is
killed by three modulo $3^N$, and need not vanish at that precision.

There is a uniform way to continue. Take $b\ge0$ with $d+b\le N$.
[NormPrecision](../tau-track/TauTrack/Corners/InertTwists/NormPrecision.lean) proves

$$
(1-\sigma_i^{-1})C_{r+n}\equiv C_{r+n-1}\pmod{p^d A_s}
\qquad(1\le n,\quad n+1<p^{b+1}).
$$

Indeed $k\binom{m_i}{k}$ is divisible by $p^N$. For
$0<k<p^{b+1}$ the integer $k$ uses at most $b$ factors of $p$.
The remaining $r-1$ norms contribute at least $r-1$ degrees, so
only $k\le n+1$ is relevant. The bound is independent of $r$.

| Extra digits $b$ at three | Guaranteed offsets $n$ | Total traces at the last offset |
|---:|---:|---:|
|0|1|2|
|1|1 through 7|8|
|2|1 through 25|26|

## 5. Why one more trace is enough

Define $P_j=T_R^j C_{r+j}$, so $P_0=C_r$ and $P_1=P$.
Within the range above [`stage_iff`](../tau-track/TauTrack/Corners/InertTwists/NormIterate.lean) proves

$$
T_R^{n-1} C_{r+n}\text{ is }G_s\text{-fixed modulo }p^d
\quad\Longleftrightarrow\quad P_{n-1}\in p^d A_s.
$$

The difference in any conductor direction gives exactly $P_{n-1}$.
One more trace makes $P_n$ fixed by all of $\Gamma_s$.
With $A_s[p^d]=0$ and $p^d$ invertible in the field, `afterZero`
descends it to a class which vanishes exactly when $P_n\in p^d A_s$.
In particular `third_at_three` applies if $d+1\le N$ and the secondary
class vanishes. This argument never divides by $h_K$.

If every preceding stage vanished, [NormChoices](../tau-track/TauTrack/Corners/InertTwists/NormChoices.lean)
allows each of the $n+1$ traces to use its own set of representatives.
Commute the trace to be replaced past the others. The remaining sum is
conductor-invariant by the preceding vanishing, so its quotient trace
is independent of the choice. The resulting cohomology class is unchanged.

This is an induction for a fixed deep support and its norm coefficients.
The order where a class first survives, its local conditions at later
stages and a comparison with the definite periods remain open.
