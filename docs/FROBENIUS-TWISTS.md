# Frobenius on the twisted Heegner points

17 December 2026 · STRUCTURES 1.366–1.368 · Lean on `codex/torsion-families`

**The same conductor sign solves two different problems.** In the
[trace relation](HEEGNER-TWISTS.md#3-the-conductor-square) it turns the
coefficient of the original curve into the coefficient of the twist.
In reduction it cancels the sign introduced by Frobenius on the twisting
root. This second calculation compares individual conjugates of points.

## 1. A uniform reduction theorem

Take $E$ from 17a1, 73a1, 89b1, 113a1, of level $N$. Let $q\ne N$ be
prime with $q\equiv3\bmod4$, $t^2-4n=-q$ and $W=E^{(-q)}$. As in the
[construction](HEEGNER-TWISTS.md#1-which-families-enter), use an imaginary
quadratic $K$ of discriminant different from $-3,-4$, with a split level
prime whose two ideal classes are distinct. Write $H_f=K[f]$ and
$\chi(a)=(a/q)$. For a Kolyvagin conductor $f$, put

$$
y_f=\chi(f)\operatorname{Tr}_{H_{qf}/H_f}\Psi_\alpha(x_{qf}),
\qquad \alpha^2=-q.
$$

Here $x$ is the original CM point and $\Psi_\alpha$ is the twist
isomorphism. Fix the places at $N,q$ and the prime divisors of twice the
chart denominator as exceptions. This is a finite set independent of the
descent prime $p$ and the depth. It may be enlarged.

For any finite Kolyvagin set outside these places, remove one place above
$r$, writing $fr$ for the original conductor and $f$ for the new one.
For **every** $\gamma\in\operatorname{Gal}(H_{fr}/K)$, with restriction
$\bar\gamma$ to $H_f$, the equality in the common reduction group is

$$
[2]\operatorname{red}_r(\gamma y_{fr}) =
[2]\operatorname{Frob}_r\operatorname{red}_r(\bar\gamma y_f).
$$

[SignedFrobenius](../tau-track/TauTrack/Corners/InertTwists/SignedFrobenius.lean)
spells this out with `ringClassRedAt` and `ringClassFrobRedAt`.
[PrimeModel.frobenius](../tau-track/TauTrack/Corners/InertTwists/FrobeniusTower.lean)
proves it for the actual twisted source, using `twoChart17`, `twoChart73`,
`twoChart89` or `twoChart113`. The theorem `PrimeModel.exists_frobenius_tower`
produces such sources for arbitrarily large prime absolute discriminants
of $K$, unramified at $q$. This step requires no nonsquare condition on
$N\bmod q$. The multiplier is exactly the one allowed by S3ₖ for odd $p$.
We have made no cancellation of 2 in the reduction group.

## 2. Why the two paths agree

**Match the summands.** Consider the square of fields from the trace proof.

```
 H_{qfr}  ─── remove r ───▶  H_{qf}
    │                          │
 remove q                   remove q
    │                          │
    ▼                          ▼
 H_{fr}   ─── remove r ───▶  H_f
```

[ConductorSquare](../tau-track/TauTrack/Corners/InertTwists/ConductorSquare.lean)
identifies the two vertical Galois groups by restriction. First compare
the horizontal groups. Inertia at $r$ fixes $H_{qf}$ and maps onto
$\operatorname{Gal}(H_{fr}/H_f)$. Both horizontal groups have order $r+1$,
so restriction is bijective. A diagram chase gives the vertical bijection.
This part works for any positive integer $q$ with $r\nmid qf$. In
particular the lower conductor can include split primes. Equality of
orders alone would leave the pairing of summands unexplained.

**Compare the CM values.** In
[InertValue](../tau-track/TauTrack/Corners/InertTwists/InertValue.lean),
write $x,y$ for the upper and lower residues. The Kronecker congruence gives
$(x-y^r)(x^r-y)=0$. The upper value satisfies $x^{r^2}=x$, so either factor
gives $x=y^r$. [ChartFrobenius](../tau-track/TauTrack/Corners/InertTwists/ChartFrobenius.lean)
uses the Bézout identity to choose a chart valid at both levels. At 17 the
ordinary chart suffices. At the other levels the Fricke formula has a
translation $T_0$. [FrickeTwo](../tau-track/TauTrack/Corners/InertTwists/FrickeTwo.lean)
proves $[2]T_0=0$ in all three models. This is where the common 2 comes
from. It does not grow with the depth.

**Follow the root.** For the long Weierstrass equation,
[TwistCoords](../tau-track/TauTrack/Corners/InertTwists/TwistCoords.lean)
computes the descended map on affine points as

$$
(X,Y)\longmapsto
\left(\alpha^2 X,\,
\alpha^3 Y-\alpha^2\frac{t-\alpha}{2}(a_1 X+a_3)\right).
$$

Changing the root negates the point. By quadratic reciprocity,
$\alpha^r=\chi(r)\alpha$ in the residue field at the odd prime $r\ne q$.
[AffineFrobenius](../tau-track/TauTrack/Corners/InertTwists/AffineFrobenius.lean)
compares the actual maps on reduction. On tracing, the sign from the root
meets the sign on the upper conductor and
$\chi(fr)\chi(r)=\chi(f)$. [TraceFrobenius](../tau-track/TauTrack/Corners/InertTwists/TraceFrobenius.lean)
uses the kernel bijection to sum and descend this comparison. No class
number is inverted.

## 3. The Siegel–metaplectic BSD conjecture

[MetaplecticTwists](../tau-track/TauTrack/Corners/InertTwists/MetaplecticTwists.lean)
separates the two assertions in the workshop's
[global conjecture](../tau-track/TauTrack/GrossZagier/SiegelMetaplecticBSD.lean).
In Lean, `SiegelMetaplecticTateEquivalenceConjecture` is equivalent to
the conjunction of realization for every rational elliptic curve and
strong BSD for every such curve. For any *given* datum, its matching
condition is equivalent to strong BSD. The tower witness plays a role in
realization. The proof of matching uses the datum's modularity, order
and leading coefficient.

Now impose $N$ nonsquare modulo $q$. Write $A$ for the Gross amplitude
and $B=|A/2|$, an odd integer. There are three concrete consequences.

1. [FamilyDatum](../tau-track/TauTrack/Corners/InertTwists/FamilyDatum.lean)
   extends `ShaAmplitude.Level11.twistDatum11`. The constructors
   `primeDatum17`, `primeDatum73`, `primeDatum89` and `primeDatum113`
   use the actual form $f_N\otimes\chi_{-q}$ on $\Gamma_0(Nq^2)$.
   All coefficients match, $r_{\rm aut}=0$ and
   $Q_{\rm aut}=\Omega_{\min}(W) A^2/4>0$. Their outstanding argument
   is `RankZeroSiegelMetaplecticBSD` for **that twisted form**.
   This includes a lift first nonzero in genus two, its Fourier expansion
   and the Böcherer identities on an inhabited admissible family. The
   original level's witness cannot simply be substituted.
2. For **any** datum on $W$, `FamilyData.automorphic_rank` forces rank
   zero. By `FamilyData.matches_iff_selmer`, matching is equivalent to
   $\#\mathrm{Sel}_{p^{2m+1}}(W)=p^{2m}$ at every odd prime, where
   $m=v_p(B)$. Equivalently $\#\mathrm{Ш}=B^2$ with Ш finite.
3. [LocalFamily.tower_matching](../tau-track/TauTrack/Corners/InertTwists/TowerMatching.lean)
   makes the remaining descent inputs explicit. For each odd $p$ take
   a source as in §1, unramified at $q$, a finite exceptional set as
   above, and an embedding of $K$. Use [S4 for the inert families](CONJUGATION-TWISTS.md) and supply
   $y_K\notin p^{m+1}W(K)$ for the [bottom trace](HEEGNER-TWISTS.md#2-why-the-order-of-operations-matters).
   The choices may vary with $p$. Then Ш is finite, its order divides
   $B^2$, and matching any supplied datum is equivalent to the **reverse**
   divisibilities $p^{2m}\mid\#\mathrm{Sel}_{p^{2m+1}}(W)$ for $p\mid B$.
   If $B=1$ this last list is empty. The inputs for every odd $p$ still
   matter in that case.

[SignedConj](../tau-track/TauTrack/Corners/InertTwists/SignedConj.lean)
proves S4 by comparing conjugation and the opposite level prime on the
twisting root. Both negate it. See [the trace test and the quaternary
criterion](CONJUGATION-TWISTS.md#3-the-arithmetic-test-on-bottom-traces)
for the remaining arithmetic and automorphic inputs.

## 4. What the pencil remembers

The relevant pencil here is the [degree of a linear combination of
Frobenius and the identity](../tau-track/TauTrack/Hub/FrobeniusPencil.lean).
It is distinct from a geometric Lefschetz pencil. The following calculations
apply more generally to an integral model and a twist of odd fundamental
discriminant $D=t^2-4n$, at a good prime $r\nmid D$. Let $a=a_r$ and
$e=\chi_D(r)$.

* [PencilTwists](../tau-track/TauTrack/Corners/InertTwists/PencilTwists.lean)
  proves that the binary Siegel index stays in the same proper class.
  When $e=-1$ the determinant-one shear gives
  $Q_{-a}(u,v-au)=Q_a(u,v)$ for $Q_a(u,v)=ru^2-auv+v^2$.
  The Weil polynomial changes by $F(X)\mapsto F(eX)$. For the real
  Weil polynomial construction in every genus $g$ the reciprocal identity
  is $z^{2g}F(r/z)=r^gF(z)$ for $z\ne0$.
* Let $T(i,j)=r^{\min(i,j)}b_{|i-j|}$, with $b_0=2$ and
  $b_d=r^d+1-\#E(\mathbf F_{r^d})$ for $d>0$. Shifting both indices by
  $k$ multiplies $T$ by $r^k$. Reversing both indices for $0\le i,j\le k$
  gives $r^{i+j}T(k-i,k-j)=r^k T(i,j)$. Thus dividing the entries by
  $r^{(i+j)/2}$ gives an exact palindrome.
* The twist multiplies entry $(i,j)$ by $e^{|i-j|}=e^i e^j$.
  [PencilSpectrum](../tau-track/TauTrack/Corners/InertTwists/PencilSpectrum.lean)
  proves $T'=JTJ$ for any finite sample of indices $v_i$, with
  $J_{ii}=e^{v_i}$ and $J^2=1$. Even irregular samples have unchanged
  characteristic polynomial. Reversal contributes $e^k$ to the signs
  themselves since $e^{k-i}=e^k e^i$.
* [PencilSign](../tau-track/TauTrack/Corners/InertTwists/PencilSign.lean)
  shows that the **entries** of the full matrix agree exactly when
  $e=1$ or $a=0$. Already $T(0,1)=a$. With $e=-1$ all even gaps agree
  and all odd gaps change sign. At trace zero all odd gaps vanish.

This separates the information retained by the spectrum from the sign
needed on points. The pencil calculation alone supplies no genus-two lift.

[The η² calculation](HEIGHT-TWISTS.md#4-what-a-change-of-coordinates-remembers)
recovers the original trace modulo 12 from the unique lower unipotent
shear when the twist sign is negative.

## Verification and sources

After the [Heegner modules](HEEGNER-TWISTS.md#verification-and-sources),
build these `TauTrack.Corners.InertTwists` modules from `tau-track/`,
one capped Lake invocation per module.

```
ConductorSquare RootFrobenius TwistCoords FrobeniusPair InertStep InertValue
ChartFrobenius FrickeTwo AffineFrobenius TraceFrobenius SignedFrobenius
FrobeniusTower MetaplecticTwists PencilTwists PencilSpectrum FamilyDatum
TowerMatching PencilSign
```

Run `lake env lean ../scripts/check-frobenius-twists.lean` under the same
8 GB cap. The audit covered 1,282 declarations in 59 application modules
and 1,323 in 21 embedding modules, including private and generated declarations.
All 302 public application theorems also passed separate `#print axioms`
checks. Only `propext`, `Classical.choice` and `Quot.sound` occurred.

The CM arguments extend `HeegnerBridge.Congruence.FrobCong` and
`HeegnerDenom.FrobCongDenom` and use `HeegnerDenom.RedFunctoriality`.
The analytic calculation uses the workshop's proofs of Gross (1987),
Proposition 6.4 and the level packages in `Corners/ShaAmplitude`.
The pencil calculations use `Hub/RelativePencil` and `S75/WeilPencil`.
No external Lean code was imported.
