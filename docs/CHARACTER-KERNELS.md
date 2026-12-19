# Which class fields can contribute?

19 December 2026 · [Theta module and mass](THETA-MODULE.md) · [Cubic pairing](CYCLIC-PAIRING.md) · [Character and point tables](CLASS-FIELD-TABLES.md) · [The map into Ш](CLASS-FIELD-POINTS.md) · [Structures](STRUCTURES.md) §§1.481–1.482

The level-17 twists at −199 and −419 have the same class group $C_9$,
the same augmentation $-3$ and the same predicted order nine.
The order of the vanishing characters tells us **where** to look for
points. The determinant of $1-s$ tells us **how much** those points
can contribute to the kernel of restriction. These tests have different
answers to the first question and the same answer to the second.

## Keep the kernels

Use $G=\mathrm{Cl}(K)=\mathrm{Gal}(H/K)$. Let
$X_D=\{\chi:\chi(\theta_D)=0\}$. Two characters with the same kernel
are faithful characters of a common cyclic quotient, hence Galois
conjugate. Since the coefficients are integers they vanish together.
All groups in the [200 rows](class-field-data/theta.jsonl) are cyclic.
Write $s$ for a generator, $h$ for the order and $S_d=\langle s^d\rangle$
for the subgroup of index $d\mid h$. Then

$$
\ker\chi=S_d \quad\Longrightarrow\quad
\chi\in X_D\quad\Longleftrightarrow\quad
\Phi_d(T)\mid \sum_{i=0}^{h-1}\theta_i T^i.
$$

This is unchanged by translation or changing generator. The field is
$H^{S_d}=K F_d$, with $F_d$ the degree-$d$ reflection field. The
`X` array records each kernel by the list of exponents `S`, its index,
the number $\varphi(d)$ of characters, the polynomial `K_adjoin` whose
root to adjoin to $K$, and the factor below. The field check verifies
the discriminant of the compositum and a cyclic group over $K$. The
cyclic class group gives uniqueness. The enumerator rejects noncyclic
rows in this step. For those the index alone would no longer specify
the kernel.

Two integer tests in [class_theta.py](../scripts/numerics/rank_ladder/class_theta.py) check the
Fourier interpretation independently for **every** subgroup.

* `invariant_indices` contains $d$ iff translation by $S_d$ fixes the
  vector, equivalently every character nontrivial on $S_d$ vanishes.
  Indeed a translation multiplies a Fourier coefficient by its character.
* `norm_push_indices` contains $d$ iff the push to $G/S_d$ is a multiple
  of its norm, equivalently every nontrivial character trivial on $S_d$
  vanishes. The transform of the push is the restriction to $S_d^\perp$.

At −419 the lists are $[9]$ and $[1,3]$ respectively. There is no
nonidentity translation symmetry. At −199 and −823 they are $[3,9]$
and $[1]$. The two kinds of symmetry cannot replace one another.

The relation $\chi(g)=1$ defines the annihilator Galois connection
of [finite abelian duality](https://math.stanford.edu/~conrad/210APage/handouts/chargp.pdf).
Double annihilation takes a subset to the subgroup it generates.
There is a precise way to see the closed pairs as cuts. Replace a
character by its kernel and incidences by subgroup inclusion
$\langle g\rangle\subseteq\ker\chi$. In the cyclic case every subgroup
is both a cyclic subgroup and a character kernel. This is the order
relation on the subgroup lattice, whose [Dedekind–MacNeille completion](https://jdhsmith.math.iastate.edu/math/GNJSi.pdf)
returns that lattice. The original character zero set need not be closed.
For example it can omit the trivial character.

**Framing.** As a rational is determined by its cut, one can ask how much
a global class is determined by its local readings. The precise statement
is that Ш is the kernel of the map to all completions. Thus the local
readings determine only the class modulo Ш. The analogy supplies no
local-to-global injectivity theorem.

## From characters to an order

Assume that the only character spaces in the rational point lattice
are those in $X_D$, each with multiplicity two over $\mathbb C$.
This is a **prediction**, including the zero multiplicities elsewhere.
It uses the rank-zero base and twist and a minimal-rank interpretation
of the central zeros. In the split integral model take two free copies
of $\mathbb Z[\zeta_d]$ for each kernel. Then the norm vanishes,
$1-s$ acts by $1-\zeta_d$ on that summand, and the predicted order is

$$
P_D=\prod_{S_d\ \text{in the list}}\Phi_d(1)^2,\qquad
v_p(P_D)=2\,\#\{d=p^j:j\ge1,\ S_d\ \text{in the list}\}.
$$

The equality follows by factoring $(T^n-1)/(T-1)$ at $T=1$, or by
the cyclotomic prime-power formula. The determinant needs only the
rational multiplicities. The direct sum description of the quotient
needs integral information. A primitive character of order 15 can
therefore contribute **rank with index one**.

There is no untested torsion factor in this calculation in the sample.
For every $p\mid h$ the `torsion_tests` certificate gives a good
$t\ne p$ inert in $K$. Its principal prime splits in $H$, and
$\#E(\mathbb F_{t^2})=(t+1)^2-a_t^2$ is prime to $p$. Reduction excludes
$p$-torsion over $H$. The `parts` dictionary records
$[(P_D)_p,(B^2)_p]$ for every $p\mid hB$. Both parts are one elsewhere.

A point in the rational $\Phi_d$ component has stabilizer exactly
$S_d$ if it is nonzero. This is the field-of-definition prediction
**modulo torsion**. There can also be other, older points over that
field. To test newness over the degree-nine field, the script takes the
relative trace of every retained point to the cubic field. It forms
the chord through the other two conjugates inducing the same cubic
embedding. The original point minus the third intersection is the
trace. At −199 and −823 all these traces are killed by four, while
the original points span rank at least six. Thus the rank bound lies
in the primitive component, independently of whether the entire
cubic rank is known.

## Every discrepancy below 1100

The complete index lists and their frequencies are
$\varnothing$ (162), $[3]$ (29), $[5]$ (6), $[9]$ (2) and
$[3,15]$ (1). The prediction agrees with $B^2$ in 150 of 200 rows,
including 113 where both equal one. Among the 38 nonempty lists it
agrees in 37. These counts compare two lattice calculations, without
assuming the order of Ш. The table gives **all 50 mismatches** with
$D=-q$.

| N | Predicted source | B² | q |
|---|---:|---:|---|
| 17 | 1 | 9 | 167, 311, 347, 479, 691, 827, 947 |
| 17 | 9 | 81 | **643** |
| 17 | 1 | 25 | 983 |
| 73 | 1 | 9 | 151, 167, 599, 647, 683, 691, 919 |
| 73 | 1 | 25 | 631, 863 |
| 73 | 1 | 49 | 983, 1039 |
| 89 | 1 | 9 | 127, 191, 683, 743, 859, 1091 |
| 89 | 1 | 25 | 359, 503, 647, 863, 883 |
| 89 | 1 | 49 | 599, 1039 |
| 89 | 1 | 81 | 383, 727, 887 |
| 113 | 1 | 9 | 71, 179, 191, 607, 619 |
| 113 | 1 | 25 | 599, 751, 811, 859, 983 |
| 113 | 1 | 49 | 839, 887, 1091 |
| 113 | 1 | 81 | 659 |

At 46 of the empty-list discrepancies $\gcd(h,B)=1$. Even allowing
unexpected ranks, cohomology is killed by $h$, so the missing prime
cannot arise this way. The tempting rule $P_D=\gcd(h,B)^2$ fails at
$(N,q)=(89,743),(113,599),(113,751)$ with $(h,B)=(21,3),(25,5),(15,-5)$.
These are the remaining three empty-list discrepancies. At $(17,643)$
the [independent descent](CLASS-FIELD-POINTS.md#4-why-643-separates-the-predictions)
fixes the actual source order at nine. This last discrepancy survives
even if the rank prediction is discarded.
