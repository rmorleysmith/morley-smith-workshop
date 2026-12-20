# A Selmer module from the CM orbit

19 December 2026 · [Structures](STRUCTURES.md) §§1.483–1.486 ·
[Pairing and division](CYCLIC-PAIRING.md) · [Character kernels](CHARACTER-KERNELS.md) · [The point map](CLASS-FIELD-POINTS.md) ·
[Fourth moment and support](THETA-SUPPORT.md) · [Transverse derivatives](A2-TRANSVERSE.md)

## Three conjectural statements

Let $K=\mathbb Q(\sqrt{-q})$, $H$ its Hilbert class field,
$G=\mathrm{Gal}(H/K)=\langle s\rangle$ of order $h$ and $c$ a reflection.
Write $F=H^{\langle c\rangle}$ and $W=E^{-q}$. Use the inert prime levels
and rank-zero hypotheses of [the four families](PRIME-TWIST-FAMILIES.md).
Assume $p$ odd and $E(H)[p]=0$. Set

$$
R=\mathbb Z_p[G],\qquad M=R/(\theta),\qquad
X_H=\mathrm{Sel}_{p^\infty}(E/H)^\vee .
$$

The dual uses the contragredient action. The centred CM vector has
$\theta(s^{-1})=\theta(s)$ and $\epsilon(\theta)=B$. Changing origin
multiplies the generator by a group element, changing orientation by
a sign. Neither changes the ideal. Use the centred generator in the
formulas with inversion.

| Name | Claim |
|---|---|
| S+ | $X_H\simeq M\oplus M$ over $R$ with $c(x,y)=(-\bar x,-\bar y)$, where $\bar s=s^{-1}$ |
| S | The same $R$-module isomorphism, forgetting the reflection |
| F | $\operatorname{Fitt}^0_R(X_H)=(\theta^2)$ |

Here S+ implies S, and S implies F by the diagonal presentation.
These are proposals. In particular a square of two **equal** cyclic
modules is much more specific than a Fitting ideal.

**Unit exception.** At $q=3$ the raw vector in three rows is $[\pm3]$.
Its augmentation is $3B$. The assertion with the raw vector would
give order nine at three where the normalized target is one. Accordingly
the primary statement uses the unit-corrected vector $[B]$ there.
Both computations are saved, with the literal version under
`module.before_units`. This normalization is necessary even for F.
It identifies an incompatibility with the target, without computing
the actual 3-Selmer group in those three rows.

The corner eigenline is copied once for each class. The translates
of the CM orbit impose the relations. In this sense the proposed
quotient resembles the passage from ideals to classes. The classical
comparisons are [Mazur–Tate (1987)](https://doi.org/10.1215/S0012-7094-87-05431-7)
and the [refined Fitting formulation](https://kurihara.math.keio.ac.jp/RefinedConjectures%28KimKuirhara%29.pdf),
[Bertolini–Darmon on the anticyclotomic main conjecture](https://www.math.mcgill.ca/darmon/pub/Articles/Research/27.Main-conjecture/pub27.pdf)
and the definite character formula of Gross (1987), in the form of
[Cai–Shu–Tian, Theorem 1.2](https://arxiv.org/pdf/1408.1733#page=3).
The finite Hilbert-field isomorphism, integral multiplicity and
reflection sign require their own arguments. In particular we do not
import an ordinary main conjecture at a supersingular prime.

## Control and the missing power of p

Write $D_L=\mathrm{Ш}(E/L)[p^\infty]$. The sequence here is

$$
0\longrightarrow H^1(G,E(H))[p^\infty]\longrightarrow D_K
 \longrightarrow D_H^G\longrightarrow0 .
$$

The first term must include the **whole primary subgroup**. Cohomology
is annihilated by $h$. If $p^2\mid h$ this alone does not bound the
exponent by $p$. For example the integral lattice with annihilator
$\Phi_p\Phi_{p^2}$ has zero norm for $C_{p^2}$ and cyclic first
cohomology of order $p^2$.

1. [Inflation and restriction](https://www.jmilne.org/math/CourseNotes/CFT.pdf)
   on geometric points give this exact segment for global first
   cohomology, with a possible obstruction in $H^2(G,E(H))$.
   By the [cyclic resolution](https://kskedlaya.org/cft/sec_cohom-cyclic.html)
   this is $E(K)/N_GE(H)$. Its $p$-part is zero since $E(K)$ is finite
   of order prime to $p$. Taking primary parts is exact on torsion groups.
2. The kernel of restriction on local point cohomology is zero.
   At the bad level $(N)$ the ideal is principal and splits completely
   in $H/K$. At every good place the extension is unramified, so the
   kernel lies in the unramified subgroup, which vanishes
   [by good reduction](https://arxiv.org/pdf/1311.6833#page=6).
   The infinite places are complex. Consequently an upstairs locally
   trivial class has locally trivial lifts, and every class in the
   global restriction kernel belongs to Ш.
3. For $E[p^\infty]$, the outer cohomology groups in inflation and
   restriction vanish since $E(H)[p^\infty]=0$. A local Kummer condition
   is vanishing of the image in local point cohomology. The preceding
   local injectivity therefore gives
   $\mathrm{Sel}_{p^\infty}(E/K)\simeq\mathrm{Sel}_{p^\infty}(E/H)^G$.
   Dualizing gives $(X_H)_G$. Over $K$ the Mordell–Weil tensor with
   $\mathbb Q_p/\mathbb Z_p$ vanishes. The rational base summand of
   $D_K$ vanishes by [the base certificates](../tau-track/TauTrack/Corners/InertTwists/BipartiteDescent.lean),
   so $D_K$ identifies with $\mathrm{Ш}(W/\mathbb Q)[p^\infty]$.

Over $F$, restriction and half-corestriction identify the plus Selmer
summand with $E/F$ and the minus summand with $W/F$. The geometric
twist is anti-equivariant. At the bottom all coinvariants of the
proposed module are minus since inversion acts trivially there.

## The algebra

Write $T$ for $s$, $u=T^h-1$ and $g=\gcd(u,\theta)$ monic. This is
the product of the cyclotomic factors for the [vanishing kernels](CHARACTER-KERNELS.md).
Write $u=gv$ and $\theta=ga$. The map $M\to\mathbb Z_p[T]/(g)$
has kernel $(g)/(gv,ga)\simeq\mathbb Z_p[T]/(v,a)$ by cancellation.
That kernel is finite since $v,a$ are coprime over $\mathbb Q_p$ and
$v$ is monic. The target is free of rank $\deg g$. Thus this is exactly
the quotient by $M_{\rm tors}$, even when different cyclotomic summands
do not split integrally.

Setting $T=1$ gives $M_G=\mathbb Z_p/(B)$ and the free quotient gives
$\mathbb Z_p/(g(1))$. The image of $(M_{\rm tors})_G$ is generated by
$g(1)$ modulo $B$, of order $p^{v_p(B/g(1))}$. In fact the map on the
left is injective since the free quotient has no invariants. Thus

$$
B^2=g(1)^2\,a(1)^2 .
$$

Under S, the first square gives the predicted class-field source
on primary parts. Indeed the dual Selmer sequence has torsion
$D_H^\vee$ when $D_H$ is finite, and its free quotient is the dual of
the point tensor. The dual of the control sequence then gives precisely
the image and quotient above. **Finiteness upstairs is an extra
hypothesis** for this reading. In general the torsion of $X_H$ sees
the quotient of $D_H$ by its divisible part. The free rank sees
Selmer corank, which can exceed Mordell–Weil rank. All point-rank and
full upstairs Ш predictions in the table include this finiteness assumption.

For $\theta=bN_G$, $g=N_G$ and $v=T-1$. The torsion is
$\mathbb Z_p/(b)$ with trivial $G$-action. The source has predicted
order the $p$-part of $h^2$ and the residual image that of $b^2$.
At −643 these two factors are both nine.

S gives two copies of $\mathbb Z_p/(B)$ at the bottom. F gives its
predicted squared order by base change of Fitting ideals along
augmentation and the structure theorem over $\mathbb Z_p$.
No upstairs finiteness assumption is required for either bottom
deduction. With all odd primes and the workshop's 2-part, S gives
[LatticeShape](../tau-track/TauTrack/Corners/InertTwists/LatticeShape.lean).

## What Lean proves

[ThetaControl](../tau-track/TauTrack/Corners/InertTwists/ThetaControl.lean) takes the integral group ring
and any module linearly equivalent to its quotient by $\theta$.
`coinEquiv` identifies the additive coinvariants with
$\mathbb Z/|\epsilon\theta|$ for any commutative group.
`primaryShape` uses the finite character dual and a supplied control
isomorphism to deduce the cyclic square. `twistShape` transfers this
to the actual primary subgroup of the rational twist given a finite
comparison, and computes its order. Taking primary parts after integral
coinvariants implements the finite bottom calculation. Neither the
control isomorphism nor S is asserted by the code.

Octo was queried for a Galois action and Pontryagin dual on the infinite
primary Selmer group over a number field extension. The returned hits
included the action on infinite places. Searches of TauTrack and
TauCeti for `Pontryagin`, `infiniteSelmer`, `selmer` with `action`,
`p∞`, `p^∞` and `galoisConj_mem_selmerGroup` found the finite-level
[SelmerConjPow](../tau-track/TauTrack/KolyvaginDeep/SelmerConjPow.lean)
and the continuous Selmer structures. I did not find the required
infinite module with its action there. The proof reuses TauCeti's
augmentation and primary cardinality and Mathlib's finite Fourier duality.

## The 200 circulants

[theta_module.py](../scripts/numerics/rank_ladder/theta_module.py) computes the integer Smith
forms and the odd-local reflection blocks. In the
[table](class-field-data/theta.jsonl), `module.free` and `torsion`
refer to **one** copy. `local` lists the requested primes and also all
odd divisors of the torsion. Its `sha`, `plus` and `minus` are invariant
factors for **both** copies, using S+ for the signs. The minus block
uses the fixed basis vector and pair sums. The plus block uses pair
differences. This basis change is invertible at odd primes. The image
generator is reduced modulo the primary part of $|B|$.

| Predicted upstairs group restricted to odd primes dividing hB | Rows |
|---|---:|
| trivial | 150 |
| $(\mathbb Z/3)^2$ | 25 |
| $(\mathbb Z/5)^2$ | 11 |
| $(\mathbb Z/7)^2$ | 7 |
| $(\mathbb Z/9)^2$ | 4 |
| $(\mathbb Z/3)^6$ | 1 |
| $(\mathbb Z/25)^2\oplus(\mathbb Z/125)^2$ | 1 |
| $(\mathbb Z/5)^2\oplus(\mathbb Z/25)^2$ | 1 |

Including all odd factors leaves 139 trivial rows. Extra factors can
be large, for example $(17,911)$ predicts $(\mathbb Z/929)^4$ despite
$|B|=1$. Of the 38 nonempty character lists only $(17,643)$ gives odd
torsion. All eight sample Smith forms are asserted in the script.
In the last three exceptional rows of the table, $(89,743)$ has plus
dimension two and minus dimension four at three. At $(113,599)$ and
$(113,751)$ the larger pair belongs to the minus part.

For each of the 162 empty lists, including the unit corrections, the
product of normalized algebraic character values agrees with the
squared determinant. The script computes
$\prod_{d\mid h}\mathrm{Res}(\Phi_d,\theta)^2$ independently of the
Smith calculation. Indeed the normalized period square is
$\chi(\theta)\chi^{-1}(\theta)$, and inversion permutes the characters.
This is an algebraic consistency check using the character formula.
It is not an independent computation of Ш or a numerical comparison
of unnormalized L-values.

## The Eisenstein vector and the missing mass

**What was already here.** An index-$n$ sublattice of $\mathbb Z^2$
has Hermite basis $(d,0),(b,n/d)$ with $0\le b<d$. Summing gives
$\sigma_1(n)$, as in [S42](S42-PROGRESS.md). The Brandt row sorts
this count by destination for $(n,N)=1$. The constant function is
the Eisenstein eigenvector. See [K7–K10](CORNERS-KEY-FACTS.md),
[Trace](CORNERS-TRACE.md) and the all-row
[Equilibria](../tau-track/TauTrack/Corners/Trace/Equilibria.lean) proofs. At 17, order the
types as hexagonal, weight one and set $b_n=B(n)_{\rm ord,hex}$.
Here the subscript $\mathrm{ord}$ labels the corner with $w=1$. Detailed balance
$w_jB_{ij}=w_iB_{ji}$ gives $B_{\rm hex,ord}=3b_n$.
Applying the weight-one row to $(-3,1)$ gives
$a_n=\sigma_1(n)-4b_n$, $b_n\ge0$. The [eigenvector](../tau-track/TauTrack/TernarySplit/Q17Eigen.lean)
and [Precision](../tau-track/TauTrack/Corners/InertTwists/Precision.lean) give the all-index mechanism.
The [enumerator](../scripts/numerics/rank_ladder/class_theta.py) independently checks all 4,706
positive indices through 5000 prime to 17.

| N | Exact modulus | Numerator of $(N-1)/12$ | Rational torsion order | Equilibrium by type, in table order |
|---|---:|---:|---:|---|
| 17 | 4 | 4 | 4 | (1,3)/4 |
| 73 | 2 | 6 | 2 | (1,1,2,2)/6 |
| 89 | 2 | 22 | 2 | (1,3,6,3,3,3,3)/22 |
| 113 | 2 | 28 | 2 | (1,3,6,6,6,3,3)/28 |

The modulus is the gcd of the differences of the primitive values.
See also [Torsion](../tau-track/TauTrack/Corners/Trace/Torsion.lean) and
[Mazur's Eisenstein ideal](https://numdam.org/item/10.1007/BF02684339/).
The total index need not occur on one elliptic quotient. Each type
has equilibrium weight $(\mathrm{mult}_i/w_i)/((N-1)/12)$.
For $q>3$, $B\equiv f_0h$ modulo this precision. At 17 this is
$B=h-4x$ for the number $x$ of hexagonal classes, recorded already
in [the point guide](CLASS-FIELD-POINTS.md) and the signed
[Gross simplex](../tau-track/TauTrack/Corners/InertTwists/GrossSimplex.lean). On nontrivial characters
the constant term disappears. This forces the corresponding factors
of two in the nonzero eigenvalues, without determining every higher
2-adic valuation. For context, Jacobi's four squares give
$8\sum_{d\mid n,4\nmid d}d$ and $E_8$ gives $240\sigma_3(n)$
in the single-class setting. The [weight-twelve congruence](../tau-track/TauTrack/S47/LatticeCongruence.lean)
$\tau(n)\equiv\sigma_{11}(n)\pmod{691}$ compares two eigenforms.

**The exact moment.** In this section write $B_0=\sum_i n_i f_i$
for the raw augmentation, equal to $B$ except at $q=3$ where it
is $3B$. With $n_i$ the counts, **$B_0^2$ plus the missing mass is
fixed by the corner counts**. The [Lean proof](../tau-track/TauTrack/Corners/InertTwists/ThetaMass.lean)
uses the additive notation for a finite abelian group and its
integral coefficient vector. With no normalization of the transform,

$$
B_0^2+\sum_{\chi\ne1}|\chi(\theta)|^2=h\sum_i n_i f_i^2 .
$$

Equality $B_0^2=h\sum n_i f_i^2$ holds exactly for constant vectors,
by Fourier inversion or zero variance. If all periods are nonzero,
AM–GM gives $\prod_\chi|\chi(\theta)|^2\le(\sum n_i f_i^2)^h$.
Under F (hence S) the **primary part** of the product for the
unit-corrected vector gives the order of the dual Selmer group at
$p$. To see this for F alone, the zeroth Fitting ideal annihilates
the module and has a non-zero-divisor generator. In the local factors
of the semilocal ring $R$, some maximal minor then generates that
ideal. By Cramer's rule all other columns lie in the span of that
square submatrix. Its determinant over $\mathbb Z_p$ has valuation
the valuation of the norm of the generator, giving the assertion.
At $q=3$ divide the raw product by $3^{2h}$ first.

At level 17 write $S$ for the hexagonal classes. Then
$\theta=N_G-4\,1_S$ and the mass is
$16x(h-x)=(h-B_0)(3h+B_0)$. Lean proves the first expression,
the augmentation and the bounds $-3h\le B_0\le h$ with equality
exactly at $S=G$ or $S=\varnothing$ respectively. Both expressions
are checked on the table. Thus the proposed order $B^2$ is at most
$9h^2$. The two class-number-three examples sit at opposite ends.
For −139, $S$ is empty. For −643 every class is hexagonal.

| Level | Mass zero, h greater than one, listed by q | Mass zero, h equal to one |
|---|---|---|
| 17 | 139, 227, 283, 619, 643, 787, 907, 1051 | 3, 7, 11, 163 |
| 73 | 31, 59, 307, 331, 379, 643, 907 | 7, 11, 43, 163 |
| 89 | 23, 83, 499 | 3, 7, 19, 43, 163 |
| 113 | 59, 107, 379, 499, 683, 907, 947 | 3, 19, 43, 67 |

There are 42 zero rows, including 25 with nontrivial class group. The
`moment` column also gives observed and equilibrium proportions,
nontrivial support and $|B|/q^{1/4}$. At 17 the mean $x/h$ over the
36 rows with $h\ge5$ is about 0.234570. The largest scaled amplitude
is about 1.787268 at 643. These are descriptive statistics.

**Sharpness and a refutation test.** For $0<x<h$ put
$m=\min(x,h-x)$. On nontrivial characters both the subset and
its complement give $|\chi(\theta)|\le4m$. Thus at least
$(h-m)/m$ nontrivial characters survive. Equality holds **exactly
when the smaller set is a coset**. Indeed equality forces each
surviving character to be constant on that set by equality in the
triangle inequality. Such characters annihilate its difference
subgroup. Fourier inversion then makes the set invariant under
that subgroup, and it lies in one coset by construction. Conversely
a coset gives precisely its annihilator as Fourier support including
the identity. The [verifier](../scripts/numerics/rank_ladder/verify_class_fields.py) checks
both directions in all 39 nonconstant rows at 17. Fourteen attain
the bound, twelve singletons and two cosets of size three at
199 and 823. Rounding up adds no cases. At 1031 the bound rounds
to 3 and all 34 survive. Exact points forcing more vanishing
characters than the bound permits would contradict the proposed
rank assignment. The saved data give no such example.

**Analytic interpretation.** With Gross's period normalization
this is a first moment of algebraic central values. Compare
[Michel–Venkatesh on nonvanishing](https://math.stanford.edu/~akshay/research/nonvanishing-Oct31.pdf),
[Michel on supersingular equidistribution](https://annals.math.princeton.edu/wp-content/uploads/annals-v160-n1-p05.pdf#page=5),
[Duke on half-integral weight and Iwaniec's estimate](https://www.math.ucla.edu/~wdduke/preprints/hyperbolic.pdf)
and [Goldfeld–Szpiro on bounds for Ш](https://www.numdam.org/item/CM_1995__97_1-2_71_0.pdf).
In the corpus [RankinSelberg/Identity](../tau-track/TauTrack/RankinSelberg/Identity.lean)
unfolds a coefficient square and [Szpiro/ModularDegree11](../tau-track/TauTrack/Szpiro/ModularDegree11.lean)
links the Petersson norm to period area at 11. The closest arithmetic
input is [GrossZagier/RankinSelbergOne](../tau-track/TauTrack/GrossZagier/RankinSelbergOne.lean),
whose `petersson_trace_eq_central_L_product` handles the trivial
class character product. Extending that trace to a class-character
weighted theta series would address the other summands. The finite
sum proof needs neither the analytic continuation nor a Szpiro bound.

**Search record.** Searches of TauTrack and docs for `Eisenstein vector`,
`Eisenstein ideal`, `Eisenstein congruence`, `Kronecker limit`,
`Chowla.Selberg`, `elliptic unit`, `Siegel unit`, `Parseval`,
`Rankin.Selberg` and `Szpiro` led to the files linked here.
[S62/StripParseval](../tau-track/TauTrack/S62/StripParseval.lean) treats an integral.
Searching TauCeti for Parseval and norm-square sums also found the torus
theory. In Mathlib's `Analysis/Fourier/FiniteAbelian` the useful
orthogonality relation is `AddChar.sum_apply_eq_ite` in
`PontryaginDuality`. The new file derives the class-character sum from
it. I did not find the two-corner character mass formula in these files.

## The unit comparison

| Question | Eisenstein side over H | Cusp side over H |
|---|---|---|
| Vanishing | All nontrivial characters kill the norm | The kernels in $X_D$ |
| First expected term | Simple zero of each nontrivial unramified class L-function at 0 | Numerically double at 1 for the vanishing characters |
| Rational module | Units modulo roots, one augmentation representation by logarithms | Predicted two copies per vanishing character |
| Integral generation | Explicit CM eta ratios generate a finite-index lattice together with roots of unity | [Two orbits](CYCLIC-PAIRING.md#what-the-saved-points-generate) suffice in the matched spans |
| Saturation | For Hajir's choice the full index is $h(H)$, so its primary factor is $p^{v_p(h(H))}$ | Index prime to tested primes in the saved span, full index unknown |
| Capitulation | $H^1(G,\mathcal O_H^\times)\simeq\mathrm{Cl}(K)$ | $H^1(G,E(H))$ embeds into Ш |

Dirichlet's logarithms give the real augmentation hyperplane on the
$h$ complex places. The unit cohomology statement follows by Hilbert 90
on principal ideals, invariance of ideals under unramified descent and
the principal ideal theorem. The simple zero follows from the gamma
factor and nonvanishing at one. The first Kronecker limit formula
turns the character derivative into logarithms of CM values. See
[Hajir, Theorem 1.1](https://matwbn.icm.edu.pl/ksiazki/aa/aa64/aa6417.pdf)
for $h-1$ eta-ratio units in a cyclic Hilbert field with the stated
index. One should specify the unit system before reading off the index.
This gives the comparison for all the unramified cases, without
claiming an integral normal basis or computing each $h(H)$.

The corpus already records [the first limit formula and Chowla–Selberg](S54-PROGRESS.md)
in TauCeti as `UpperHalfPlane.tendsto_epsteinZeta_sub` and
`TauCeti.NumberField.chowlaSelberg_classMean`, and
[SiegelDistribution](../tau-track/TauTrack/S52/SiegelDistribution.lean) proves
the distribution relation. See the [dictionary](DICTIONARY.md).
The saved point coordinates have no comparable formula at present.
The constant vector recovers the rational support but
$\mathbb Z[G]/(N_G)$ is torsion-free even when a unit index has
prime factors. A naive analogue of S would miss that index.

## What would refute the claims?

A failure of the bottom order refutes all three. An order-correct
noncyclic half at the bottom would refute S and S+ while leaving F
possible. Wrong reflection signs alone can refute S+. A character
rank exceeding the predicted multiplicity contradicts S. A smaller
rank tests S together with finiteness upstairs. F does not determine
multiplicities at a zero of the determinant. An exact nonzero pairing
at −643 would have contradicted even F using the certified first layer.
The [actual zero](CYCLIC-PAIRING.md) passes this test. No calculation
here establishes the upper bound or the full module isomorphism.

The unit comparison warns against deducing S from a correct rank
and character support alone. The constant vector cannot see an
elliptic-unit index. Testing the integral relations separately is
a reason to retain F alongside S.
