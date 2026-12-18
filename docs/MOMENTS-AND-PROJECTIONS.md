# Which moments survive?

The [local order proof](DERIVATIVE-KERNELS.md#the-local-order-identity)
uses the first moment of a **finite orbit**. The other two calculations
below record leads from the parallel workshop discussion on 18 December
2026. Their new identities are outside the Lean audit.

## Symmetry in the checked proofs

For the complex structure geodesics in
[NoetherAllGenera](../tau-track/TauTrack/SiegelNoether/NoetherAllGenera.lean)
the charge $\mu=JV$ satisfies $J\mu J^{-1}=-\mu$. Conjugation preserves
trace, so $\operatorname{tr}(\mu^{2k+1})=0$. See also the conserved
block charges in [NoetherSiegelCalculus](../tau-track/TauTrack/SiegelNoether/NoetherSiegelCalculus.lean).

For a cyclic derivative, inversion replaces the nonzero index $j$
by $M-j$. The weights add to $M$, including the fixed index when $M$
is even. This is the symmetry behind the first-moment identity
$2\sum j=M(M-1)$. The working modulus $n$ divides $M$ and is odd,
so the total weight vanishes modulo $n$. Compare the integral inversion
calculation in [DerivativeInvariance](../tau-track/TauTrack/Kolyvagin/DerivativeInvariance.lean).
What matters for descent is that this cancellation still works after
a Galois translate. Normality of inertia is the reason. The analogy
with the real trace calculation gives no map of Noether charges to
Galois cohomology. In particular a conserved angular momentum would
require a specified continuous symmetry acting on the arithmetic data.

There is also a checked algebraic statement on the doubled arithmetic
module. [The pairing charge](WALK-SIZE.md#what-a-conservation-law-supplies)
has a dilation symmetry. The first variation and the reciprocity sum
are formalized separately. The arithmetic consequence comes from the
two remaining local terms and cyclicity of the local images.

## A full-series test for the two nonzero A₂ branches

Write $C$ for the coset of $(2,-1,-1)/3$ in the zero-sum lattice,
and $-C$ for its opposite. For $a>|b|$ take
$Z=i\left(\begin{smallmatrix}a&b\\ b&a\end{smallmatrix}\right)$
and the convention $\exp(\pi i\,\mathrm{tr}(GZ))$. Define
$M_j(a)=\sum_{x\in C}e^{-\pi a\|x\|^2}x^{\otimes j}$. Changing
$y$ to $-y$ in the second series, expanding the exponential and
contracting tensors gives

$$
\Theta_{++}(Z)-\Theta_{+-}(Z)
=-2\sum_{j\ge1,\ j\ {\rm odd}}
\frac{(2\pi b)^j}{j!}\|M_j(a)\|^2.
$$

Absolute convergence follows from $2|x\cdot y|\le\|x\|^2+\|y\|^2$,
leaving Gaussian decay at $a-|b|$. The first moment is zero by cyclic
coordinate symmetry. If all odd tensors vanished, expanding
$\sin(2\pi x_1)$ and summing against the Gaussian would give zero
(the Gaussian also dominates the absolute exponential expansion).
But $x_1\equiv-1/3\bmod 1$, so the sum is $-\sqrt3/2$ times a positive
mass. Thus the difference has sign $-\operatorname{sgn}(b)$ for
$b\ne0$. For a general lattice coset of order greater than two, a dual
character nonreal on that coset gives the same test.

The path $a=\cosh t,\ b=\sinh t$ links this test to
[NoetherBlockSplitting](../tau-track/TauTrack/SiegelNoether/NoetherBlockSplitting.lean).
The argument does not determine whether the cubic term is nonzero
at every scale. [QuarterJet](../tau-track/TauTrack/Corners/InertTwists/QuarterJet.lean)
treats the shortest shell.

## A discriminant-independent test for the Gross square

Use the workshop's Brandt weights $w_i$, eigenvector $\psi$ in the
normalization of the first eigenline, oriented counts $e_i$,
$\phi_i=w_i\psi_i$, $c_i=e_i/(2w_i)$ and $B=\phi^\mathsf T c$.
Let $R_j$ be the matrix of quaternary representation counts at $j$ and
$G_j=c^\mathsf T R_j c/2$. An entrywise certificate
$\sum_j\lambda_j R_j=2\phi\phi^\mathsf T$ gives
$B^2=\sum_j\lambda_j G_j$ and, by polarization, the corresponding
product for two discriminants. The parallel calculation reports the
following exact rational checks.

| Level | Candidate expression for $B^2$ |
| --- | --- |
| 11, 17, 19 | $3G_1-G_2$ |
| 73 | $-2G_3+G_5-2G_6+G_7+G_{10}$ |
| 89 | $2G_1+4G_3-2G_4-G_{12}+G_{15}$ |
| 113 | $2G_1+G_4-2G_6+G_7-2G_{12}+G_{15}+G_{18}$ |

For an inert prime discriminant $D=-q$ with $q\equiv3\bmod4$ and
$1\le j<N$, compare [GrossProp64Trace](../tau-track/TauTrack/Corners/Embeddings/GrossProp64Trace.lean)
and [PrimeD](../tau-track/TauTrack/GrossPrime/PrimeD.lean). With
$H=2h(D)/\#\mathcal O_D^\times$ and $r_D(u)=\sum_{d\mid u}\chi_D(d)$
the proposed evaluation is
$G_j=H r_D(j)+\sum_{1\le k<jq/N} r_D(k)r_D(jq-Nk)$.
The next check is to prove the matrix entries directly from the finite
tables. Even a formal evaluation of the square would leave the Selmer
lower divisibility to prove.
