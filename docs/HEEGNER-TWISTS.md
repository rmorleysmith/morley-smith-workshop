# Heegner points on the four negative prime twist families

17 December 2026 · STRUCTURES 1.363–1.365 · Lean on `codex/torsion-families`

**What repeats is the trace law.** Start with the original prime-level
parametrisation. Change the conductor, twist the point, and sum its conjugates.
At every depth, removing one new inert prime multiplies the point below by the
same integer that governs the local Euler factor of the twist.

For example, write $y_{rs}$ for the point obtained with two distinct
Kolyvagin primes $r,s$. Tracing first over $r$ gives $a_r(W)y_s$.
Tracing again gives $a_r(W)a_s(W)y_1$. The opposite order gives the same
point. The equality lives in the group of points over the bottom ring class
field. Individual conjugates need not equal one another. If either coefficient
vanishes, the trace vanishes even though the upper point could be nonzero.

## 1. Which families enter

Let $E$ have prime level $N$, let $q$ be a distinct prime congruent to 3
modulo 4 and put $W=E^{(-q)}$. Use an integral presentation
$t^2-4n=-q$, for instance $t=1$ and $n=(q+1)/4$. The four inputs of
[PrimeModels](../tau-track/TauTrack/Corners/InertTwists/PrimeModels.lean) use the actual parametrisations and
Hecke theorems of the corpus.

| Curve | Lean input | Parametrisation | $\Delta(E)$ |
|---|---|---|---|
| 17a1 | `model17` | `bridge17` | $-17^4$ |
| 73a1 | `model73` | `frickeBezout73` | $-73^2$ |
| 89b1 | `model89` | `bezout89` | $-89^2$ |
| 113a1 | `model113` | `bezout113` | $-113^2$ |

A single chart suffices at 17. At the other levels, the Fricke chart covers
zeros of the first denominator. [CMChart](../tau-track/TauTrack/Corners/InertTwists/CMChart.lean) proves the
same evaluation, Artin action and Hecke sum in both cases.
`PrimeModel.twist` supplies the twist and good reduction away from $N,q$.
The extra condition that $N$ is a nonsquare modulo $q$ enters the
[earlier BSD applications](PRIME-TWIST-FAMILIES.md). The point construction
works without it.

Write $H_f=K[f]$ for the ring class field of an imaginary quadratic field
$K$. We exclude discriminants $-3,-4$ in the trace law. Choose a split level
prime whose two ideal classes differ in the maximal order. This distinction
persists at all conductors prime to $N$. The theorem
[`PrimeModel.exists_tower`](../tau-track/TauTrack/Corners/InertTwists/TwistedDescent.lean) uses the
[auxiliary fields](../tau-track/TauTrack/Corners/InertTwists/Auxiliary.lean) for $Nq$ and produces arbitrarily
large prime absolute discriminants with $q$ unramified. In particular, the
base field may have class number greater than one.

## 2. Why the order of operations matters

[GenusRoot](../tau-track/TauTrack/Corners/InertTwists/GenusRoot.lean) proves $\sqrt{-q}\in H_q$.
The norm of a generator of the form $a+qy$ is a square modulo $q$.
Quadratic reciprocity and Bauer's theorem convert the splitting calculation
into a field inclusion. This argument works for any imaginary quadratic
$K$, even without splitting of $q$.

Choose one root $\alpha$ for the whole tower. It gives an additive
isomorphism $\Psi$ on geometric points. By [TwistMap](../tau-track/TauTrack/Corners/InertTwists/TwistMap.lean)
it commutes with automorphisms fixing $\alpha$ and picks up a minus sign
under those sending $\alpha$ to $-\alpha$. Let $x_f$ denote the CM point
of the trivial ideal class on $E$. With $\chi_q(a)=(a/q)$, define

$$
z_f=\operatorname{Tr}_{H_{qf}/H_f}\Psi(x_{qf}),\qquad
y_f=\chi_q(f)z_f.
$$

The Kolyvagin conductors are prime to $Nq$. The general signed formula
also makes sense for $q\mid f$, when the scalar is zero.
Twisting upstairs lets us take an ordinary trace on $W$. Moving $\Psi$
outside that sum requires weighting each original conjugate by its sign
on $\alpha$.

[TwistedOrbit](../tau-track/TauTrack/Corners/InertTwists/TwistedOrbit.lean) gives the exact bottom point,
viewed in geometric points, as

$$
y_K=\operatorname{Tr}_{H_1/K} y_1
=\Psi\left(\sum_{\sigma\in\operatorname{Gal}(H_q/K)}
\frac{\sigma\alpha}{\alpha}\,\sigma x_q\right).
$$

Here the ratio denotes the integer sign. There is no averaging, division
by two or extra class number. This is the point to test for divisibility.
It is chosen before the descent prime and exceptional set.

## 3. The conductor square

For an inert prime $r\nmid qf$ there are two paths down the same tower.

```
 H_{qfr}  ─── remove r ───▶  H_{qf}
    │                          │
 remove q                   remove q
    │                          │
    ▼                          ▼
 H_{fr}   ─── remove r ───▶  H_f
```

[RelativeTrace](../tau-track/TauTrack/Corners/InertTwists/RelativeTrace.lean) descends the orbit sum and
proves transitivity by decomposing the restriction kernel into cosets.
Only the horizontal step needs a cyclic group of order $r+1$.
[HeegnerNorm](../tau-track/TauTrack/Corners/InertTwists/HeegnerNorm.lean) identifies that orbit with the Hecke
fibre even when the starting conductor contains split factors.

On the upper edge the root is fixed, so $\Psi$ commutes with the trace.
The two paths give $\operatorname{Tr}z_{fr}=a_r(E)z_f$. This explains why
the second sign matters. Multiplicativity gives
$\chi_q(fr)=\chi_q(f)\chi_q(r)$, while
[TwistFrobenius](../tau-track/TauTrack/Corners/InertTwists/TwistFrobenius.lean) proves
$a_r(W)=\chi_q(r)a_r(E)$ at common good places, including 2. Therefore
[TwistedPoint](../tau-track/TauTrack/Corners/InertTwists/TwistedPoint.lean) gives the twisted norm relation.

For finite sets $T\subseteq S$ of Kolyvagin places outside a set containing
$N,q$, write $f_S$ for the product of their rational primes. The theorem
[`ReadySource.trace_subset`](../tau-track/TauTrack/Corners/InertTwists/TwistedSystem.lean) gives

$$
\operatorname{Tr}_{H_{f_S}/H_{f_T}} y_{f_S}
=\left(\prod_{u\in S\setminus T}a_{r_u}(W)\right)y_{f_T}.
$$

For level-$p^m$ places, $p$ odd and $m\ge1$, each factor is divisible by
$p^m$. Thus `ReadySource.trace_power` puts the trace in
$p^{m|S\setminus T|}\mathbf Z y_{f_T}$. This is a lower bound on the
divisibility of a trace **from above**. It gives no upper bound on the
divisibility of $y_K$. The [earlier square scaling](NODES-AND-SCALING.md)
concerns coefficient indices. Here each prime is removed once, and the
auxiliary field must be fixed throughout the comparison.

## 4. What reaches the Selmer bound

[TwistedDescent](../tau-track/TauTrack/Corners/InertTwists/TwistedDescent.lean) feeds these points to
[`RingClassHeegnerPointsMulDeep`](../tau-track/TauTrack/KolyvaginDeep/Interface.lean).

| Field | Status for the twisted points |
|---|---|
| S1 | `system` constructs the point over the required ring class field for every finite set. |
| S2 | `lifted_trace` uses the prescribed group-ring generator and normalisation. |
| S3ₖ | [Proved with $k=2$](FROBENIUS-TWISTS.md#1-a-uniform-reduction-theorem) outside a fixed finite set. This works for every odd descent prime. |
| S4 | [Proved for the four inert twist families](CONJUGATION-TWISTS.md#2-three-signs-and-a-trace). Conjugation acts by sign $-1$ up to the projected Artin translate and torsion. |
| S5 | `trace_empty` descends to the same $y_K$ for every $p$ and exceptional set. |

`ReadySource.Compatibility` contains exactly S3ₖ and S4, including their
witnesses. `ReadySource.globalInput` also requires a finite exceptional set,
$q$ unramified in $K$, and $y_K\notin p^{v_p(|A/2|)+1}W(K)$ for the Gross
amplitude $A$. The [existing descent](../tau-track/TauTrack/Corners/InertTwists/GlobalInput.lean) then applies.
The reverse Selmer divisibilities at primes dividing $A/2$ remain separate.
[CompleteTower](../tau-track/TauTrack/Corners/InertTwists/CompleteTower.lean)
now supplies both compatibility fields in the inert families. The
[trace test](CONJUGATION-TWISTS.md#3-the-arithmetic-test-on-bottom-traces)
allows integer combinations across auxiliary fields.

[FrobeniusTower](../tau-track/TauTrack/Corners/InertTwists/FrobeniusTower.lean)
now supplies the S3ₖ component for all four models. The sign on the twisting
root cancels the sign from the change of conductor. See the
[conductor square argument](FROBENIUS-TWISTS.md#2-why-the-two-paths-agree)
and the [remaining metaplectic matching test](FROBENIUS-TWISTS.md#3-the-siegelmetaplectic-bsd-conjecture).

## 5. Where Beilinson–Bloch enters the corpus

Tau Ceti's `AlgebraicGeometry/Chow/Basic.lean` defines $CH_k$ by quotienting
cycles by rational equivalence. [GKSCycle](../tau-track/TauTrack/Zeta12/GKSCycle.lean)
constructs the Gross–Kudla–Schoen modified diagonal on a curve cube and
proves cancellation under the one- and two-factor projections for positive
dimensional cycles. [GKSKunneth](../tau-track/TauTrack/Zeta12/GKSKunneth.lean)
proves vanishing of the pairing in a Künneth model. [S68](S68-BB-WRAP-UP.md)
records the named comparisons for the $C_{12}$ motive, the Rankin–Selberg
central zero, and the conditional Abel–Jacobi exclusion of torsion through
order 1000. Full non-torsion, a rank upper bound and a height identity remain
open there.

Matt Broe's [paper](https://arxiv.org/abs/2509.03602) explains in
[Proposition 3.12 and the introduction](https://arxiv.org/pdf/2509.03602)
how a comparison of Chow motives relates Beilinson–Bloch for a smooth cubic
threefold to BSD for its intermediate Jacobian. Theorem 1.1 treats certain
pencils over finite fields. For $C_{12}^3$ the first question is which
summand of the modified diagonal admits a comparable correspondence. The
$P$ piece has a $(3,0)$ component, so the description by a Tate twist of
$H^1$ of an abelian variety cannot simply be transferred to all of $P$.
No such comparison is used in the proof above.

## Verification and sources

Build the following modules under `TauTrack.Corners.InertTwists` after the
[previous batch](NODES-AND-SCALING.md), one capped Lake invocation per module.

```
GenusRoot TwistFrobenius RelativeTrace TwistMap CMChart HeegnerNorm
TwistedPoint PrimeModels TwistedSystem TwistedOrbit TwistedDescent
```

From `tau-track/`, run `lake env lean ../scripts/check-heegner-twists.lean`
under the same cap. The audit covered 910 constants in 41 application modules
and 1,323 in 21 embedding modules. All 235 public application theorems also
passed separate `#print axioms` checks. Only `propext`, `Classical.choice`
and `Quot.sound` occurred.

The proofs adapt the workshop's BSD99 root and twisting arguments,
HeegnerBridge transport, HeegnerDenom charts and KolyvaginDeep descent.
Classical inputs include quadratic reciprocity, Bauer's theorem, complex
multiplication, Hecke correspondences and Kolyvagin's derivative construction.
Broe's paper is context for the cycle question. No external Lean code was imported.
