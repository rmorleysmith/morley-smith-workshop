# Recovering the parent theta component

Ordinary Siegel pinching keeps the zero last coset and kills the others.
The side discussion suggested measuring the rate of decay along each
nonzero branch. The resulting normalization works in **every genus**.

## 1. One normalization per coset

Use the workshop's even Euclidean lattice setting and the convention
$\exp(\pi i\operatorname{tr}(GZ))$. In the last coset $b$ let $m_b$
be the minimum of $Q(x)=\|x\|^2/2$ and $r_b$ the number of minimizers.
[ThetaMinimum](../tau-track/TauTrack/Corners/InertTwists/ThetaMinimum.lean)
proves existence of the finite nonempty shell and `normalized_tower`,

$$
\lim_{t\to\infty}\frac{\exp(2\pi m_b t)}{r_b}
  \Theta^{g+1}_{(a,b)}(\operatorname{diag}(Z,it))=\Theta^g_a(Z).
$$

The same shell works for every parent and every genus. The proof uses
the block factorization and Gaussian summability of
[SiegelMetaplecticTower](../tau-track/TauTrack/Braiding/SiegelMetaplecticTower.lean).
After rescaling the last series, the summands for $t\ge1$ are bounded by
$e^{2\pi m_b}e^{-2\pi Q(x)}$. Dominated convergence selects exactly the
minimizers. At the zero coset the normalization is one.

A nonzero parent has all children nonzero simultaneously for sufficiently
large $t$. Starting with genus zero, `tower_simultaneous_ne_zero` gives
a single point at each genus at which **all** the coset components are
nonzero. This is a statement about lattice theta components on a block
diagonal path. A linear combination can still cancel.

## 2. A₂ remembers a sign word up to global reversal

[TernaryShell](../tau-track/TauTrack/Corners/InertTwists/TernaryShell.lean)
works with the two nonzero translates in the sum-zero plane, multiplying
coordinates by three for exact arithmetic. The plus triples sum to zero
and are all $-1\bmod3$. Their minimizers are the permutations of
$(2,-1,-1)$. Negation gives the minus branch. Undoing the scaling gives
three vectors $v_i=e_i-(1,1,1)/3$ with squared norms $2/3$ and mutual
pairings $-1/3$. Thus each nonzero branch has first shell $3q^{1/3}$,
where $q=e^{2\pi i\tau}$. The corresponding scalar in the limit is
$e^{2\pi t/3}/3$.

For a sign word $s$ of length $g>0$ consider the rank-one Gram matrix
$(2/3)ss^\mathsf T$. Its diagonal forces each entry onto the minimum shell.
The off-diagonal entries force the same vertex index throughout. Exactly
three tuples contribute for the two possible words $s,-s$ individually,
and none for other words. In the scaled coordinates Lean uses $6ss^\mathsf T$.

Fixing the first sign gives $2^{g-1}$ linearly independent **coefficient
vectors**. The evaluation matrix on those targets is three times the identity.
An analytic independence theorem would require identifying these counts
with the shifted series coefficients and applying Fourier uniqueness.
The calculation uses chosen ordered coordinates. It does not establish
an intrinsic Cantor set on a moduli space.

## 3. The first distinction is cubic

For genus two retain the off-diagonal variable $z$ and write $u=e^{cz}$
with $c=2\pi i/3$. The first joint shell gives

$$
C_{++}=3u^2+6u^{-1},\qquad C_{+-}=3u^{-2}+6u.
$$

Three ordered pairs have equal vertex indices and six have distinct ones.
The two values are both 9 at $z=0$. Lean proves the difference factors as
$3(u-1)^3(u+1)/u^2$ and computes every derivative,

$$
(C_{++}-C_{+-})^{(n)}(0)=3(1-(-1)^n)(2^n-2)c^n.
$$

The derivatives of orders zero, one and two vanish. The third is $36c^3$.
This is a result about the first joint coefficient. Setting $z=0$ first
loses this information.

These results and the [Heegner trace proof](NONVANISHING-TWISTS.md) both
retain information discarded by an unweighted sum or an ordinary limit.
There is no claimed identification between the two constructions. In
particular the shifted boundary theorem does not supply a Böcherer identity
for the four twists. For build and audit details see
[verification](NONVANISHING-TWISTS.md#verification-and-attribution).


## 4. The two odd residue classes

[QuarterJet](../tau-track/TauTrack/Corners/InertTwists/QuarterJet.lean)
acts on the entire function $f=C_{++}-C_{+-}$ by $Rf(z)=f(iz)$.
Since $f$ is odd, $R^2f=-f$. For $c\ne0$ the cubic derivative detects
the exact stabilizer. The identity $f(i^nz)=f(z)$ for every $z$ holds
precisely when $4\mid n$ (`gap_rotation_iff`).

For $\lambda=\pm i$ let $f_\lambda=(f-\lambda Rf)/2$.
These two projections sum to $f$ and satisfy $Rf_\lambda=\lambda f_\lambda$.
A derivative of order $n$ at zero picks up $i^n$, so `quarterPart_residues`
and `quarterPart_leading` give

| Eigenvalue | Orders retained modulo four | First nonzero derivative at zero |
| --- | --- | --- |
| $-i$ | 3 | $f_{-i}^{(3)}(0)=36c^3$ |
| $i$ | 1 | $f_i^{(5)}(0)=180c^5$ |

The first derivative in the second row cancels because $2^1-2=0$.
This rotation concerns one coefficient as a function of $z$. Extending
it to the entire Siegel domain would require further arguments.
[Odd traces](ODD-TRACES.md) describes a conditional rotation on paired
cyclic factors of Ш. A comparison between the two actions remains open.
