# The cubic coefficient remembers the origins

[Ring class coefficients](RING-CLASS-COEFFICIENTS.md) identifies the ideal below
with the content of a class-group element, recovers it from the relative
augmentation square modulo the cube and records the control at $-167$.

[Two passes](TWO-PASSES.md) · [Coefficients and descent](SECONDARY-DESCENT.md) · [Ledger](STRUCTURES.md) §§1.462, 1.466–1.469

A test at level 17 produced a surprise. With $D=-199$ and conductor
$197\cdot593$ the mixed derivative is **zero modulo nine**. Yet in the
enumerator's coordinates the coefficients of $X^2Y$ and $XY^2$ are
$1$ and $2$ modulo three. Does a cubic coefficient provide a second
test of primitivity?

For the definite two-prime table, [DerivedCubic](../tau-track/TauTrack/Corners/InertTwists/DerivedCubic.lean)
gives a precise answer. Fix the generators and allow the origins
permitted by the CM walks. Write $M_A$ for the mixed moment of the
fibre over $A$ and $M=\sum_A M_A$. At any odd allowed modulus $d$,

$$
\boxed{\ \{\text{attainable }[X^2Y]F\} =
 \left\{\sum_A u_A M_A\ \bigg|\ u_A\in\mathbb Z/d\right\}. \ }
$$

Thus the range is an ideal. The traced moment $M$ is unchanged.
Over a prime field, either every $M_A$ vanishes and the cubic always
vanishes, or **every residue occurs**. This includes the possibility
that the sum $M$ vanishes by cancellation. The range as a whole
does carry information about the fibres.

## The two identities

Use the [binomial coordinates](SECONDARY-DESCENT.md#1-one-coefficient-calculation-two-settings)
on a definite table with both Hecke margins zero modulo $d$.
Write $H_A=\sum_{i,j}\binom i2 j f_A(i,j)$, $H=\sum_A H_A$.
These are coefficients with separate variables. They use the
standard representatives of the two cyclic coordinates.

1. Start the first walk at $t_A$ instead of zero. In the new table,
   $f'_A(i,j)=f_A(i+t_A,j)$. Then $M'_A=M_A$ and
   $H'_A=H_A-t_A M_A$. The pure $j$ term disappears by the margin.
   `Pair.rebase` constructs actual new cycles with the same generators.
2. Let $A^*=C_W A^{-1}$ and choose the reflection offsets $x_A,y_A$
   from `Positive.central`. Substituting $(x_A-i,y_A-j)$ in the
   reflected table gives $H_A+H_{A^*}=(x_A-1)M_A$. Both pure-axis
   sums disappear. Summing over the permutation of the classes gives
   `Pair.cubic_trace`,

$$
2H+M=\sum_A x_A M_A .
$$

Consequently $H$ already belongs to the ideal of the $M_A$.
Choosing $t_A=(x_A-1)/2$ modulo $d$ kills $H$, and subtracting any
$u_A$ from these choices realizes $\sum_A u_A M_A$. All the residues
lift to valid starting indices because $d\mid\ell+1$.
See `Pair.cubic_rebase`, `Pair.cubic_range` and `Pair.cubic_dichotomy`.
If a **single common** origin change were imposed, the change in $H$
would instead be $-tM$. Independent origins are essential.

## Reproducing the example

The [exact script](../scripts/check-derived-pairs.py) with `--deep`
returns the following exceptional-class counts by residues modulo three,

$$C=\begin{pmatrix}
29164&29094&29618\\
29933&29533&29220\\
29373&29249&29200
\end{pmatrix}.$$

Its integral mixed moment is $-28294263$, divisible by nine.
At 17 the weight is four times the exceptional indicator minus one.
Here each residue bin receives the same constant contribution, which
drops out of the mixed sums modulo three. For $v=(0,1,2)^t$ and
$w=(0,0,1)^t$ the entries of $w$ are $\binom i2$ modulo three. Thus

$$
4v^t C v=0,\qquad 4w^t C v=1,\qquad 4v^t C w=2
\quad\text{in }\mathbb F_3 .
$$

In particular these two mixed cubic terms cancel on the diagonal.
The numerical calculation uses the workshop enumerator outside Lean.
The Lean result classifies the coefficients on its mathematical
walk model. Identifying the implemented enumerator with that model
remains a separate verification.

This explains why an origin-dependent coefficient needs care on the
definite side. The [second trace](SECONDARY-DESCENT.md#3-the-second-trace)
on the auxiliary Heegner side handles an analogous dependence on
transversals. It acts on a different group of points. The cubic
calculation furnishes no comparison of Selmer classes across the two fields.
