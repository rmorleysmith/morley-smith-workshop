# The transverse expansion of the two nonzero A₂ components

20 December 2026 · [Structures](STRUCTURES.md) §§1.487–1.488 · [Selmer module](THETA-MODULE.md) · [Fourth moment](THETA-SUPPORT.md)

A transverse derivative measures how the two elliptic factors interact
as the off-diagonal entry $z$ moves away from zero. The first separation
of the two signs occurs in degree three, everywhere on the diagonal.
The fifth derivative uses the **same angular mode** with an extra norm
in each factor. A new mode first becomes available at nine.

## Which lattice is being summed?

Write $\omega=e^{2\pi i/3}$, $c=2\pi i/3$ and
$C=1+(1-\omega)\mathbb Z[\omega]$. For $a=x+y\omega$,
$N(a)=x^2-xy+y^2$ and $a\in C$ means $x+y\equiv1\bmod3$.
The map to [TernaryShell](../tau-track/TauTrack/Corners/InertTwists/TernaryShell.lean) is

$$
a\longmapsto (2x-y,\,2y-x,\,-x-y).
$$

The entries sum to zero and each is $-1\bmod3$. The inverse takes
the first and second differences from the last coordinate and divides
by three. The actual Euclidean vector divides the displayed triple
by three. The dot product of two such vectors is
$(a\bar b+\bar a b)/3$. In particular the first shell gives the
three vertices and squared norm $2/3$.

In [the tower convention](../tau-track/TauTrack/Braiding/SiegelMetaplecticTower.lean)
the exponent is $\pi i\,\mathrm{tr}(GZ)$. For diagonal entries $t,u$
in the upper half-plane and off-diagonal entry $z$, define

$$
\Theta_{++}=\sum_{a,b\in C}
 e^{cN(a)t+cN(b)u}e^{c z(a\bar b+\bar a b)},\qquad
 F(z)=\Theta_{++}(z)-\Theta_{++}(-z).
$$

Negating $b$ gives $\Theta_{+-}$. The factor of two from the
off-diagonal entries of the trace is already in $c$.
[A2Transverse.gap](../tau-track/TauTrack/Corners/InertTwists/A2Transverse.lean) implements this difference
shell by shell, with the sign change inside each finite sum. Lean uses
the explicit Eisenstein parametrization. The identification with the
general tower's abstract lattice and the coordinate changes here are
mathematical identifications in this guide.

## The two and the three

[S56](S56-PLAN.md) uses the **primary** fibre $a\equiv1\bmod3$ in the
ring, which is smaller than $C$. Modulo 3 the latter consists of
the three distinct residues $(1,0),(0,1),(2,2)$, represented by
$1,\omega,\omega^2$. Thus $C$ is the disjoint union of the three
rotations of the primary fibre. They preserve each norm shell.
[A2Coset](../tau-track/TauTrack/Corners/InertTwists/A2Coset.lean) embeds the existing
[ladderRho](../tau-track/TauTrack/S56/RungMultiplicativeRho.lean) in $\mathbb C$ and
uses this product indexing.

Let $R_r(m)=\sum_{a\in C,N(a)=m}a^r$ and
$R_r(t)=\sum_m R_r(m)e^{cmt}$. Rotation gives the factor
$1+\omega^r+\omega^{2r}$, zero unless $3\mid r$. On the primary
fibre the conjugate sum equals the original sum, so the trace weight
$a^r+\bar a^r$ in [Ladder27](../tau-track/TauTrack/S56/Ladder27.lean) counts it twice.
This is the two in `rung_cast` and
[`rung_three`](../tau-track/TauTrack/S56/RungThree.lean). Consequently

$$
R_3(m)=\tfrac32\,\mathrm{rung}(3,m)
      =3[q^m]\eta(3\tau)^8,\qquad R_3(t)=3\eta(t)^8 .
$$

The last step evaluates [eta9Form](../tau-track/TauTrack/S56/RungForms.lean) at
$\tau=t/3$. The factor two cancels before changing variables.
In particular the primary [fourth rung](../tau-track/TauTrack/S56/RungFour.lean)
need not vanish, although $R_4$ on the larger coset does.

## Pair the binomial terms

For shell norms $m,n$ let $S_k(m,n)$ sum $(a\bar b+\bar a b)^k$.
For odd $k$, pair $j$ with $k-j$ and use
$(a\bar b)(\bar a b)=mn$. The two remaining powers give equal
sums by conjugation. With $r=k-2j$ this proves

$$
S_k(m,n)=
\sum_{\substack{1\le r\le k\\r\equiv3\bmod6}}
 2\binom{k}{j}(mn)^j R_r(m)R_r(n).
$$

[`pairSum`](../tau-track/TauTrack/Corners/InertTwists/A2Angular.lean) works over a commutative ring
with involution given the shell norm, equal conjugate moments and
the rotation vanishing. [`shells`](../tau-track/TauTrack/Corners/InertTwists/A2Coset.lean) discharges
these hypotheses. This is the coefficient version of the
[Jacobi–Anger expansion](https://dlmf.nist.gov/10.12).
The angular Fourier order $r$ records angular momentum in the
circle representation. The threefold symmetry selects the multiple
of three, and subtraction selects odd parity.

Let $D=q\,d/dq$ with $q=e^{2\pi i t}$. Then $3D$ multiplies
each term by its norm. The two signs double the odd derivatives,

$$
F^{(k)}(0)=2c^k\sum_r 2\binom{k}{j}
  (3D)^jR_r(t)\,(3D)^jR_r(u).
$$

### Why the derivatives are legitimate

The [Gaussian proof](../tau-track/TauTrack/Corners/InertTwists/A2Transverse.lean) follows the majorant
argument in `summable_shiftMajorant` and `summable_norm_thetaShiftTerm`
of the tower. In shell coordinates it uses the elementary bound
$\#C_m\le48(1+m)^2$ from the coordinate box of the S56 fibre,
and $|a\bar b+\bar a b|\le m+n$. Set
$\beta=\pi\min(\Im t,\Im u)/3>0$. On $|c||z|<\beta$ each difference
block is bounded by
$2\#C_m\#C_n e^{-\beta(m+n)}$. This is summable by
`Real.summable_pow_mul_exp_neg_nat_mul`. The open disc suffices
for every derivative at zero. [`jets`](../tau-track/TauTrack/Corners/InertTwists/A2Radial.lean)
differentiates the locally uniform limit of holomorphic finite sums
by induction. The same argument applied to $R_3$, using absolute
convergence at half the imaginary part, gives
$3D R_3=3E_2\eta^8$ by the eta logarithmic derivative.

### The two proved identities

For all $t,u\in\mathbb H$, [A2Contact](../tau-track/TauTrack/Corners/InertTwists/A2Contact.lean)
proves `third`, `fifth` and `third_ne_zero`,

$$
\begin{aligned}
F'''(0)&=36c^3\eta(t)^8\eta(u)^8\ne0,\\
F^{(5)}(0)&=180c^5(E_2\eta^8)(t)(E_2\eta^8)(u).
\end{aligned}
$$

Even derivatives vanish by parity and $S_1=0$ by rotation. Hence
the contact order is exactly three, one less than the weight of
$\eta^8$. This extends the [minimum-shell jets](../tau-track/TauTrack/Corners/InertTwists/QuarterJet.lean).
With **normalized** $D_3 F=F'''(0)/(36c^3)$,
$(D_3 F)^3=\Delta(t)\Delta(u)$ follows from $\eta^{24}=\Delta$.

## Higher rungs and a separate occurrence of Δ

These are coefficient checks outside Lean. The
[integer script](../scripts/numerics/rank_ladder/a2_transverse.py) checks 16 coefficients of
each quotient prediction, stripping the common fractional power.

| r | Predicted $R_r/(3\eta^8)$ |
|---|---|
| 3 | $1$ |
| 9 | $E_6$ |
| 15 | $E_6^2-31752\Delta$ |
| 21 | $E_6(E_6^2-2095632\Delta)$ |

The multiplier argument is short. In the [harmonic theta transformation of Eholzer–Skoruppa](https://arxiv.org/pdf/hep-th/9410077#page=8)
for $A_2$, $a^r$ is harmonic of degree $r$ and adds $r$ to weight one.
For odd $r$ the components are $(0,R_r,-R_r)$ by negation.
Translation acts on this line by $\omega$. For inversion, the
signature-two factor $-i$ times the finite Fourier matrix with
entries $e^{-2\pi i (a,b)}/\sqrt3$ acts by
$-i(\omega-\omega^2)/\sqrt3=1$. These are the weight-four
$\eta^8$ multipliers. Dividing gives a level-one form of weight
$r-3$, regular at the cusp since $N\ge1$ and regular inside since
eta has no zeros. For $r=3\bmod6$ the first three points give constant
coefficient one after dividing by three. The dimensions at weights
0, 6, 12, 18 are 1, 1, 2, 2. The next coefficient therefore fixes
the correction in the last two rows. At rung 15 the discriminant
enters independently of cubing the normalized cubic derivative.

The **even** sum $\Theta_{++}+\Theta_{+-}$ selects multiples of six.
Then the plus and minus components agree and inversion also mixes
in the zero coset. The natural description retains the level-three
vector of theta components.

### Context and prior work

Compare [Eichler–Zagier](https://link.springer.com/book/10.1007/978-1-4684-9162-3)
on Jacobi forms, [Ibukiyama](https://ems.press/content/serial-article-files/41177)
on Taylor coefficients and differential operators, and
[Satoh, Böcherer and Yamazaki on Garrett's pullback](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0727-14.pdf).
At order zero the tower's `siegelThetaShift_fromBlocks` already
gives the product for an individual lattice. Quaternionic sums add
a projection onto the desired eigenforms. See
[YoshidaGenusTwo](../tau-track/TauTrack/GrossZagier/YoshidaGenusTwo.lean),
[SiegelLevel](SIEGEL-LEVEL.md) and
[Böcherer–Schulze-Pillot](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/A5296F586FA130B600A8511A3596C1FE/S0027763000006322a.pdf/siegel_modular_forms_and_theta_series_attached_to_quaternion_algebras_ii.pdf).
The A₂ calculation illustrates the separation into elliptic factors.
It supplies no comparison with the Selmer module.

Octo's query on Jacobi–Anger, binomial conjugates, Gaussian summability
and theta derivatives returned the Jacobi theta derivative API.
Searches of TauTrack and TauCeti covered `rung_three`, `rung_four`,
`RungForms`, `LadderRing`, `RungMultiplicative`, `TernaryShell`,
`siegelTheta`, `summable_shiftMajorant`, `Jacobi.Anger` and both
orders of `binomial` and `conjugate`. The [abstract ladder](../tau-track/TauTrack/S56/LadderMul.lean)
and its Eisenstein specialization provide the primary fibre.
I found the Li coefficient derivative formula and no corresponding
all-odd shell factorization in those searches. Run
`python3 scripts/numerics/rank_ladder/a2_transverse.py` to replay
21 shells through norm 61 for all 14 excluded powers up to 21,
441 ordered shell pairs each for orders 3 and 5 and 144 each for
7, 9, 11 and 15.

Open question — is the moment order $g$ of $\mathrm{Tr}(\rho^g)$ related to the Siegel genus?
