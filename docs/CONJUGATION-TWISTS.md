# Complex conjugation on the twisted Heegner systems

17 December 2026 · STRUCTURES 1.369–1.372 · Lean on `codex/torsion-families`

**All five point relations hold for the doubled system.** For each of
17a1, 73a1, 89b1 and 113a1 at level $N$, take a prime $q\equiv3\bmod4$
with $N$ a nonsquare modulo $q$. Write $W=E^{(-q)}$, in any integral
presentation $t^2-4n=-q$. The nonsquare condition already used in
[odd descent](PRIME-TWIST-FAMILIES.md) now determines the sign of
complex conjugation on the twisted points.

The next arithmetic question concerns the size of the bottom trace in
the Mordell–Weil group. All five relations would make sense even if
that trace were zero. We give a sufficient integral test in §3 and
a separate construction for the automorphic side in §4.

## 1. Reflection of the CM orbit

For a positive conductor $f$ put $\Delta=f^2\operatorname{disc}(K)$.
The principal lattice of the imaginary quadratic order has generator

$$
\tau=\frac{\Delta+i\sqrt{-\Delta}}{2},
\qquad -\bar\tau=\tau-\Delta .
$$

The right side differs from $\tau$ by an integer. Translation invariance
of $j$ makes the principal singular modulus real. The dihedral action
in [CMConj](../tau-track/TauTrack/HeegnerBridge/CMConj.lean) now yields

$$
\overline{j_f(a)}=j_f(a^{-1}),\qquad
j_f(a)\in\mathbf R\ \Longleftrightarrow\ a^2=1
$$

for every Picard class $a$. The equivalence uses injectivity of the CM parametrization. See [RealJ](../tau-track/TauTrack/Corners/InertTwists/RealJ.lean).

On an orbit of order four compare multiplication by its generator
with complex conjugation. The labels in the first row are class positions.

| Input | $1$ | $a$ | $a^2$ | $a^3$ |
|---|---|---|---|---|
| Multiply by $a$ | $a$ | $a^2$ | $a^3$ | $1$ |
| Conjugate the singular modulus | $1$ | $a^3$ | $a^2$ | $a$ |

This is the same reflection as complex conjugation of the fourth roots
of unity. No assumption of four-torsion enters the general proof. The
class labels do not assert that the singular moduli are roots of unity.

## 2. Three signs and a trace

Write $H_f=K[f]$, $\alpha=\sqrt{-q}$, $\Psi=\Psi_\alpha$ and use the
[previous points](HEEGNER-TWISTS.md#2-why-the-order-of-operations-matters)

$$
y_f=\chi_q(f)\operatorname{Tr}_{H_{qf}/H_f}\Psi(x_{qf}).
$$

Here $N\nmid f$, the auxiliary field $K$ has discriminant different from
$-3,-4$ and the two level prime classes in the maximal order differ.
Take complex conjugation $c$ for the chosen embedding. Upstairs, let
$\sigma$ denote the Artin translate of the opposite prime above $N$,
using the CM convention for this order.

| Action | Formula | Proof |
|---|---|---|
| Fricke after reflection | $cx=-\sigma x+T_0$ with $T_0$ torsion | [ChartConj](../tau-track/TauTrack/Corners/InertTwists/ChartConj.lean) |
| Conjugation on the root | $c\alpha=-\alpha$ | [TwistConj](../tau-track/TauTrack/Corners/InertTwists/TwistConj.lean) |
| Artin on the root | $\sigma\alpha=(N/q)\alpha=-\alpha$ | [ArtinSign](../tau-track/TauTrack/Corners/InertTwists/ArtinSign.lean) |

[LevelProduct](../tau-track/TauTrack/Corners/InertTwists/LevelProduct.lean)
gets the product of the level primes from distinctness and their norms.
At the opposite prime, arithmetic Frobenius raises residues to the
$N$th power. Reciprocity computes the sign. As $N$ is odd and different
from $q$, the two roots remain distinct on reduction. The inverse Artin
convention has exactly the same sign.

Both automorphisms therefore pick up a minus sign when moved through
$\Psi$. The calculation on actual points is

$$
c\Psi(x)=-\Psi(cx)=\Psi(\sigma x)-\Psi(T_0)
=-\sigma\Psi(x)-\Psi(T_0).
$$

Inversion permutes the relative trace kernel, so conjugation commutes
with the sum. [TraceConj](../tau-track/TauTrack/Corners/InertTwists/TraceConj.lean)
and [SignedConj](../tau-track/TauTrack/Corners/InertTwists/SignedConj.lean)
give S4, already on the undoubled points,

$$
cy_f=-\left.\sigma\right|_{H_f}y_f+t_f,\qquad
t_f=-\chi_q(f)\operatorname{Tr}_{H_{qf}/H_f}\Psi(T_0).
$$

The discrepancy is torsion, with no averaging. The same conjugation works
at every conductor. Doubling enters through the [Frobenius comparison](FROBENIUS-TWISTS.md),
independently of this sign calculation.

[CompleteTower](../tau-track/TauTrack/Corners/InertTwists/CompleteTower.lean)
packages S1–S5 in `ReadySource.doubled` as a
`RingClassHeegnerPointsDeep` of sign $-1$ and bottom point $2y_K$.
`PrimeModel.exists_complete_tower` supplies arbitrarily large auxiliary
prime absolute discriminants, unramified at $q$. The exceptional set is
fixed before $p$ and can be enlarged. The multiplier 2 is a unit for
the odd descent primes.

[CommonTower](../tau-track/TauTrack/Corners/InertTwists/CommonTower.lean)
works for any positive product $M$. One field and embedding work for
all prime models of levels dividing $M$ satisfying the two chart conditions,
odd level and nonsquare hypothesis. In particular `four_complete` uses
$M=17\cdot73\cdot89\cdot113$ and the same $q\equiv159\bmod49\,922\,948$
as [Simultaneous](../tau-track/TauTrack/Corners/InertTwists/Simultaneous.lean).
Each curve still has its own points and trace.

## 3. The arithmetic test on bottom traces

Fix one family member and form the additive subgroup $I\subseteq\mathbf Z$
generated by $\varphi(y_K)$, allowing all complete sources at the fixed
$N,q,E,W$ unramified at $q$, and additive maps $\varphi:W(K)\to\mathbf Z$.
These are integral coordinates. They vanish on torsion. Points from different
fields enter the same integer calculation only after applying their own maps.

[TraceLattice](../tau-track/TauTrack/Corners/InertTwists/TraceLattice.lean)
proves for every $0\ne b\in I$ that

$$
\mathrm{Ш}(W)\text{ is finite},\qquad \#\mathrm{Ш}(W)\mid |b|^2 .
$$

Indeed for odd $p$, put $m=v_p(|b|)$. If all the generators were divisible
by $p^{m+1}$ then $b$ would be too. Thus at least one bottom trace lies
outside $p^{m+1}W(K)$. Apply the workshop's deep Kolyvagin theorem to its
doubled system, with the existing local and residual-image theorems.
Every $p$-power torsion layer of Ш has order dividing $p^{2m}$. At 2,
triviality of Ш[2] gives triviality of every higher layer by induction.
The finite-layer test then gives the displayed bound.

In particular a single trace of infinite order suffices for finiteness.
By Mordell–Weil, the quotient by torsion is finite free over $\mathbf Z$,
so some integral coordinate of that trace is nonzero. [The auxiliary construction with inert q](NONVANISHING-TWISTS.md)
now gives such a trace in each family.

Let $A$ be the Gross amplitude and $B=|A/2|$.
[TraceMatching](../tau-track/TauTrack/Corners/InertTwists/TraceMatching.lean)
gives one sufficient relation for all the required odd upper bounds,

$$
2^k(A/2)\in I\quad\text{for some }k\ge0.
$$

For example, two *hypothetical* coordinates $6B$ and $10B$ would give
$2B$ by subtraction of $10B$ from $2\cdot6B$. Neither coordinate alone
would give the desired bound at every odd prime. Once this relation is
proved, matching a supplied datum is equivalent to the reverse divisibilities
$p^{2m}\mid\#\mathrm{Sel}_{p^{2m+1}}(W)$ for $p\mid B$ and $m=v_p(B)$.
For $B=1$ the relation alone implies strong BSD. Establishing the relation
for the constructed traces is open.

[Trace heights and the Gross amplitude](HEIGHT-TWISTS.md) identifies
the height subgroup with the square of this coordinate subgroup. One
positive normalized height reduces the relation to witnesses at just
the odd primes of excess valuation.

## 4. A criterion in all genera

The [all-genera lattice results](../tau-track/TauTrack/GrossZagier/AllGeneraUnification.lean)
give a second use of the arithmetic of signs. Take any finite family of
positive definite even quaternary Gram matrices $G_i$ with rational weights
$w_i$. In each genus $g$ put

$$
Y_g(Z)=\sum_i w_i\Theta_{G_i}^{(g)}(Z),\qquad
c_g(T)=\sum_i w_i\#\{X\in\mathbf Z^{4\times g}:X^tG_iX=T\}.
$$

[QuaternarySum](../tau-track/TauTrack/Corners/InertTwists/QuaternarySum.lean)
proves the Fourier expansion, invariance under relabelling and the limit
$\Phi Y_{g+1}=Y_g$. By Fourier uniqueness $Y_g$ vanishes identically
exactly when all $c_g(T)$ vanish. A single nonzero coefficient in genus
$r$ implies nonvanishing in every genus $g\ge r$. If a higher genus
vanished identically then its boundary limit would vanish too.

[QuaternaryDatum](../tau-track/TauTrack/Corners/InertTwists/QuaternaryDatum.lean)
builds `RankZeroSiegelMetaplecticBSD` for a nonzero weight-two form from
the following arithmetic input.

1. The one-vector counts cancel for every genus-one index.
2. Some admissible negative fundamental discriminant has a nonzero
   principal genus-two coefficient.
3. The principal Böcherer identity holds for this form and these
   coefficients on the admissible negative fundamental discriminants,
   with a positive rational Brandt constant.

Petersson positivity and the base discriminant imply nonvanishing of
the central value. The same square identity then detects vanishing of
each admitted twist. The constructor `forTwist` supplies nonzeroness of
the twisted form from its first coefficient. `matching_of_arithmetic`
connects this criterion and the trace relation to the matching test.

[QuaternaryEleven](../tau-track/TauTrack/Corners/InertTwists/QuaternaryEleven.lean)
checks the criterion on the corpus's three level-eleven lattices with
weights $(3,-2,-1)/12$, base discriminant $-3$ and constant $2/5$.
It proves the existing Yoshida sum nonzero in every genus $g\ge2$.
For the four families one still needs appropriate lattices, weights
and arithmetic identities for the forms at $Nq^2$. The level-eleven
calculation does not supply those data.

## Verification and sources

After the [Frobenius modules](FROBENIUS-TWISTS.md#verification-and-sources),
build the following `TauTrack.Corners.InertTwists` modules from `tau-track/`,
one capped Lake invocation per module.

```
RealJ LevelProduct ChartConj ArtinSign TwistConj TraceConj SignedConj
CompleteTower CommonTower QuaternarySum QuaternaryDatum QuaternaryEleven
TraceLattice TraceMatching
```

Run `lake env lean ../scripts/check-conjugation-twists.lean` under the
same 8 GB cap. The audit covers 1,473 declarations in 73 application
modules and 1,323 in 21 embedding modules. The 350 public application
theorems also passed independent `#print axioms` checks. Only `propext`,
`Classical.choice` and `Quot.sound` occurred.

The conjugation proofs adapt `HeegnerBridge/SystemConj` and use
`Kolyvagin/RingClassDihedral`. The descent uses `KolyvaginDeep/Main`.
The quaternary proofs generalize `GrossZagier/YoshidaGenusTwo` using
`Siegel/LatticeCholesky`, `GrossProjections`, `GrossDefiniteFormula`
and `BochererBridge`. No external Lean code was imported.
