# Gross amplitudes and the first definite unit

[Conductor pairs](CONDUCTOR-PAIRS.md) · [STRUCTURES](STRUCTURES.md) §§1.114, 1.253, 1.316, 1.349, 1.372, 1.458–1.461

**Precision update.** [Model.definite_visible](../tau-track/TauTrack/Corners/InertTwists/DefinitePrecision.lean) needs only $k=m+1$ at $m=v_p(B)$ under realization and even root jumps. The earlier larger precision below remains sufficient.

[Four families](PRIME-TWIST-FAMILIES.md) · [Derivative kernels](DERIVATIVE-KERNELS.md) · [Rank and depth](RANK-BEYOND-THREE.md) · [The fifth jump](FIFTH-PEAK.md)

**What repeats?** With each pair of auxiliary primes one can remove
one row from a diagram of paired cyclic factors. After a strict decrease
the next operation removes the new, shorter row. A single integer
survives this entire process. It measures the common divisibility of
the coefficients at the cores.

**Status in Lean.** The [arithmetic layer test](ARITHMETIC-LAYERS.md)
proves that existence of the old abstract layer already includes the
paired upper bound. The geometric twist map and integral root comparison
are proved. Arithmetic realizations, primitivity and the separate
[Siegel witness](#6-return-to-the-four-families) remain open. See the
[source hypotheses](DEFINITE-SOURCES.md) for the distinctions at three.

## 1. A diagram to read by columns

Take $E$ of level $N=17,73,89,113$ as in [the family theorem](PRIME-TWIST-FAMILIES.md),
$D=-q$, $W=E^D$ and $B=A/2$. Here $A$ is the integral ternary amplitude.
Use $p$ for an odd coefficient prime, $m=v_p(|B|)$ and $k=2m+1$.
This is the [existing finite test](../tau-track/TauTrack/Corners/InertTwists/PrimaryTest.lean)
at order $p^k$, including $k=1$ away from $B$.

A vertex is a finite set of sites. An even vertex carries a scalar.
At an odd vertex we read the coordinate of a class on a free line.
Both readings lie in $\mathbb Z/p^k$ and have depth $v$ in $[0,k]$,
where zero in the ring has depth $k$.

Suppose each row of length $e$ represents **two** cyclic factors
of order $p^e$. Omit the extra free line at an odd vertex. Column $j$,
indexed from zero, counts the rows with $e>j$. Its height is $c_j$.
The sum of the heights is the half-length $M$ of the paired part.
Lean uses arbitrary finite columns. Ordering them visually by height
leaves the row lengths unchanged.

Here is an example with paired exponents $3,2,2,1$ and defect one.
The table illustrates the formula, without assigning a curve to it.

| Sites | Columns at a minimum | Remaining half-length | Minimum depth |
|---:|:---|---:|---:|
| 0 | 4, 3, 1 | 8 | 9 |
| 2 | 3, 2, 0 | 5 | 6 |
| 4 | 2, 1, 0 | 3 | 4 |
| 6 | 1, 0, 0 | 1 | 2 |
| 8 | 0, 0, 0 | 0 | 1 |

Reading down the last column recovers the four exponents by subtraction.
Subtracting one from every entry in that column would give exactly the
same exponents and a primitive system.

## 2. Why a single detector handles strict decreases

[LocalEdge](../tau-track/TauTrack/Corners/InertTwists/BipartiteLocal.lean)
contains the local hypotheses. For adjacent even and odd vertices let
$b_h,a_h$ be the two image lengths at depth $h$. Assume they sum to
$h$ and the two kernels have the same length. Writing $C_h,D_h$ for
the sums of the first $h$ paired columns, the kernel equations give

$$
2C_h-b_h=h+2D_h-a_h,\qquad C_h-D_h=b_h.
$$

Use one even localization on all the $p^h$-torsion subgroups. Its maximum
image order cannot decrease with $h$. Multiplying a witness at $h+1$
by $p$ puts it in the previous layer and loses at most one digit.
Thus $0\le b_{h+1}-b_h\le1$. Taking differences proves that **every
column loses zero or one**. This step uses the actual additive map
and its maximal image orders.

A fresh reading of order $p^e$, where $e$ is the longest row, forces a
total loss of at least $e$. Exactly $e$ columns can decrease, so each
of them must decrease. A fresh full reading of the odd free generator
then preserves every column on the return to even parity.
[System.ofLocal](../tau-track/TauTrack/Corners/InertTwists/BipartiteLocal.lean)
takes these two fresh-site hypotheses, local edge data and residual
exchange. [System.step and extend](../tau-track/TauTrack/Corners/InertTwists/BipartiteRigidity.lean)
iterate the two moves inside nested supports, regardless of ties.

The odd image of a free generator can lose digits. Its loss is at least
$b_k$ and is exactly $b_k$ when $C_k<k$. Indeed the odd paired part
is killed by $p^{D_k}$, while $a_k=k-b_k>D_k$ in this case. A maximal
image of order $p^{a_k}$ must therefore get that order from its free
summand. The order version of reciprocity identifies the even scalar
with the localization of the odd class up to a unit. The proof keeps
the weaker inequality when $C_k\ge k$.

## 3. Why the defect is common

A core has no paired part. An even core has no nonzero residual class.
An odd core has one available. Fix an even target core. At an even
core any change of one site stays in the core by interlacing. At an odd
core a nonzero class must fail some condition of the target. That site
lies in the symmetric difference. The residual exchange hypothesis
says changing it reaches an even core. Thus each step can shorten the
distance to the target by one.

[Residual.closer and core_const](../tau-track/TauTrack/Corners/InertTwists/BipartiteCore.lean)
prove propagation using just this local rule. On core edges reciprocity
preserves depth. Reversing the row removals proves the finite form of
[Howard's rigidity theorem, §2.5](https://arxiv.org/pdf/1202.6353#page=13),

$$
v(s)=\min\{k,\delta+M(s)\}.
$$

This is a proof from stated finite local hypotheses. Howard's
construction of the Selmer sheaf and the arithmetic reciprocity laws
are separate inputs to an arithmetic realization.

## 4. The first unit and its search depth

Suppose the initial reading is visible, $v(\varnothing)<k$. Write $c_j$
for the initial columns. [System.minimum](../tau-track/TauTrack/Corners/InertTwists/BipartiteProfile.lean)
bounds every support of size at most $2r$ and attains equality at exactly
$2r$. In the notation of [Kim, Theorem 4.24 and equation (4.1)](https://arxiv.org/pdf/2203.12161#page=18)
the rank-zero formula at this precision is

$$
D_{2r}=\delta+\sum_{j<k}\max(c_j-r,0),\qquad
D_{2r}-D_{2r+2}=\#\{j:c_j>r\}.
$$

A definite unit exists through size $2r$ precisely when $\delta=0$
and every $c_j\le r$. In particular if $v(\varnothing)=m$, primitivity
is equivalent to a unit at **exactly $2m$ sites**. This bounds support
size. No bound on the size of the individual primes follows. A pair
suffices at valuation one. A single pair can also suffice at higher
valuation if every column has height at most one.

[System.scale](../tau-track/TauTrack/Corners/InertTwists/BipartiteScaling.lean)
multiplies all coefficients by $p^a$ with the same column data. The
local system laws survive. While the new root stays visible, each
minimum and the defect increase by $a$. For $a>0$ and $k>0$ all
units disappear. This explains why a proof based only on the jumps
cannot supply primitivity. A fixed Gross normalization is extra
information and in general changes under this operation.

## 5. What happens at three

For the standard admissible primes in [Kim, §4.1](https://arxiv.org/pdf/2203.12161#page=11)
one needs $\ell^2\ne1\bmod p$ and $\ell\ne p$. This is impossible
at three. The [earlier conductor derivatives](RANK-BEYOND-THREE.md#1-the-depth-statements-in-the-literature-corrects-rank-ladder-2)
use a different set of primes at every odd characteristic.

[auxiliary_frobenius_basis](../tau-track/TauTrack/Corners/InertTwists/BipartiteThree.lean)
exhibits the two signed lines at the workshop's Kolyvagin places over the
full coefficient ring. With the stated good reduction and Galois
hypotheses, either sign $\epsilon$ gives diagonal entries
$\epsilon,r\epsilon$ for residue cardinality $r$.
Compare [Sweeting, Definition 3.1.2](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=20).
This supplies finite local linear algebra only. The passage to patched
primes, the level-raised forms and the two reciprocity laws still need
proof. [Sweeting's Theorem D](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=4)
uses first nonvanishing to measure coranks. The test here asks for a unit.

## 6. Return to the four families

[OddBase](../tau-track/TauTrack/Corners/InertTwists/BipartiteDescent.lean)
is proved for all four original curves using the existing base BSD
theorems. The rational odd Selmer group vanishes. Over an imaginary
quadratic field conjugation acts by $-1$ on the entire odd Selmer group
of the base curve. Indeed the trace of any class descends, hence vanishes.
[The explicit twist](../tau-track/TauTrack/Corners/InertTwists/GeometricExplicit.lean)
reverses this sign, including on the local Kummer conditions. Descent
therefore identifies the quadratic group with the rational twist group.

[Layer.ofQuadratic](../tau-track/TauTrack/Corners/InertTwists/BipartiteMatching.lean)
uses this descent. A layer requires the finite system, a first coefficient
equal to $B$ up to a unit and a paired decomposition at the root representing
the actual Selmer group. Its exponents are free to vary. The system then
forces their values via the successive minima. In particular

$$
\#\text{Ш}(W/\mathbb Q)[p^\infty]\,p^{2\delta}=p^{2m}.
$$

[Layer.primary and size](../tau-track/TauTrack/Corners/InertTwists/BipartiteComparison.lean)
show the whole primary group is already visible at depth $m-\delta$.
This uses just one layer. At every prime where both descriptions are
available, [Layer.peaks_iff](../tau-track/TauTrack/Corners/InertTwists/BipartiteComparison.lean)
identifies the [odd peak criterion](FIFTH-PEAK.md) with the conjunction
of a definite unit test and the auxiliary trace witness at $p^{m+1}$.
No identification between the individual primes or classes is required.

At $(N,D)=(73,-31),(89,-23)$ the workshop proves $A=-6$. With a
3-layer, one nonzero rational 3-Selmer class is equivalent to a definite
unit on a pair. The two 3-primary possibilities have orders 1 and 9.
[residual_iff_nine](../tau-track/TauTrack/Corners/InertTwists/BipartiteComparison.lean)
retains the tests at other odd primes. No such class or 3-layer is
supplied in these examples.

[FamilyData.definite](../tau-track/TauTrack/Corners/InertTwists/BipartiteMatching.lean)
uses layers at **every** odd prime to prove finiteness and the upper
divisibility. Only primes dividing $B$ need the added unit test for strong BSD.
The same equivalence applies to any supplied Siegel–metaplectic datum.
The theorem `definite_of_arithmetic` accepts the existing
[quaternary criterion](../tau-track/TauTrack/Corners/InertTwists/QuaternaryDatum.lean)
for constructing such a datum. Finding those quaternary sums at level
$Nq^2$ remains a distinct construction.

**Next arithmetic checks.** Construct the [actual local and raised data](ARITHMETIC-LAYERS.md#4-what-an-arithmetic-realization-must-supply)
and prove the two reciprocity laws, detection, residual exchange and
duality. Treat primes dividing the level or field discriminant separately.
At a genuinely raised core compare local factors and periods before
using any [rank-zero input](DEFINITE-SOURCES.md#4-the-precise-role-of-rank-zero-bsd).
