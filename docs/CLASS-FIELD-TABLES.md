# Class-field points, character tests and conductors

19 December 2026 · [Theta module and mass](THETA-MODULE.md) · [Cubic pairing](CYCLIC-PAIRING.md) · [The map into Ш](CLASS-FIELD-POINTS.md) · [Structures](STRUCTURES.md) §§1.477–1.481 · [Earlier ring class coefficients](RING-CLASS-COEFFICIENTS.md)

## Reading the evidence

Write $D=-q$, $K=\mathbb Q(\sqrt D)$, $H$ for the Hilbert class field
and $F$ for the field fixed by a reflection in $\mathrm{Gal}(H/\mathbb Q)$.
The [point file](class-field-data/points.jsonl) gives every defining
polynomial in the variable $a$, all retained points and their finite-field
certificates. The [theta file](class-field-data/theta.jsonl) gives the
complete orbits, including the corner counts. These are computations
outside Lean.

In the tables $[v]_j$ repeats a block $v$ exactly $j$ times.
The order column estimates $\operatorname{ord}_{s=1} L(E/F,s)$
**numerically**. Point counts exclude points killed by four.
Rank bounds use **exact reductions**, except that the upper bound at
−643 needs the [octic descent](CLASS-FIELD-POINTS.md#4-why-643-separates-the-predictions).
The source column gives a divisor of $\#H^1(\mathrm{Gal}(H/K),E(H))$
using [the cyclic calculation](CLASS-FIELD-POINTS.md#2-where-the-group-comes-from)
and the workshop rank-zero inputs. A dash means the search supplies
no positive rank bound. A missed point says nothing about the rank.

## The cubic and quintic fields

All rows here have prime class number equal to the degree of $F$.
The theta vectors and $B$ use the orientation of the scripts.

| Level | q | Defining polynomial | θ | B | Order | Points | Rank | Source divisor | B² |
|---|---|---|---|---:|---:|---:|---:|---:|---:|
| 17 | 139 | a³−8a−9 | [1]₃ | 3 | 2 | 4 | ≥2 | 9 | 9 |
| 17 | 283 | a³+4a−1 | [1]₃ | 3 | 2 | 2 | ≥2 | 9 | 9 |
| 17 | 907 | a³−a²−7a+12 | [1]₃ | 3 | 2 | 3 | ≥2 | 9 | 9 |
| 17 | 23 | a³−a−1 | [−3,1,1] | −1 | 0 | 0 | — | — | 1 |
| 17 | 31 | a³+a−1 | [−3,1,1] | −1 | 0 | 0 | — | — | 1 |
| 17 | 107 | a³−a²+3a−2 | [−3,1,1] | −1 | 0 | 0 | — | — | 1 |
| 17 | 211 | a³−2a−3 | [−3,1,1] | −1 | 0 | 0 | — | — | 1 |
| 17 | 379 | a³−a²+a−4 | [−3,1,1] | −1 | 0 | 0 | — | — | 1 |
| 17 | 643 | a³−2a−5 | [−3]₃ | −9 | 2 | 3 | **2** | **exactly 9** | 81 |
| 17 | 227 | a⁵−a³−2a²+3a+4 | [1]₅ | 5 | 4 | 14 | ≥4 | 25 | 25 |
| 17 | 619 | a⁵−a⁴+4a³−5a²+3a+2 | [1]₅ | 5 | 4 | 8 | ≥4 | 25 | 25 |
| 17 | 787 | a⁵+2a³−7a²+10a−4 | [1]₅ | 5 | 4 | 6 | ≥4 | 25 | 25 |
| 17 | 1051 | a⁵−a⁴−3a³−15a²−2a−4 | [1]₅ | 5 | 4 | 8 | ≥4 | 25 | 25 |
| 73 | 31 | a³+a−1 | [−1]₃ | −3 | 2 | 6 | ≥2 | 9 | 9 |
| 89 | 23 | a³−a−1 | [1]₃ | 3 | 2 | 7 | ≥2 | 9 | 9 |
| 113 | 59 | a³+2a−1 | [−1]₃ | −3 | 2 | 7 | ≥2 | 9 | 9 |

Changing the level at fixed $q=23$ or $31$ keeps the cubic field.
In each comparison the nonconstant vector at 17 becomes constant
at the other level, and two independent points appear.

## Cyclic class group of order nine

All three level-17 rows have $B=-3$ and predicted order nine.
Write $F_3\subset F_9=F$ for the cubic and degree-nine fields.
Each entry below lists the cubic result first.

| q | θ | Push to C₃ | Order | Points | Rank | Source divisor over H |
|---|---|---|---|---|---|---|
| 199 | [−3,1,1]₃ | [−9,3,3] | 0 / 6 | 0 / 19 | — / ≥6 | 9 |
| 823 | [−3,1,1]₃ | [−9,3,3] | 0 / 6 | 0 / 8 | — / ≥6 | 9 |
| 419 | [−3,1,1,1,−3,−3,1,1,1] | [−1]₃ | 2 / 2 | 3 / 1 | ≥2 / ≥2 | 9 |

| q | Cubic | Degree nine |
|---|---|---|
| 199 | a³−a²−4a−3 | a⁹−a⁸−3a⁶+3a³+3a²+5a+1 |
| 823 | a³−5a−7 | a⁹−3a⁸+12a⁷−27a⁶+47a⁵−67a⁴+71a³−59a²+35a−25 |
| 419 | a³−4a−5 | a⁹−2a⁷−4a⁶+4a⁵+10a⁴−a³−8a²+8a+8 |

For 199 and 823 only the primitive order-nine characters vanish.
For 419 only the characters of order three vanish among the nontrivial
characters. This follows by reducing the integer polynomial of the
vector modulo $\Phi_9$ and $\Phi_3$. The point counts are independent
searches in different bases. At 419 the better cubic witnesses remain
independent in $F_9$. In particular the single direct hit upstairs is
no upper bound. The order-nine calculation gives no assertion that
the integral lattice splits into the two cyclotomic parts.

Direct PARI evaluation at −199 in this cubic presentation gives
$L(E/F_3,1)\simeq4.192766$. Its reduced polynomial is $a^3-a^2+4a-1$.
At −419 the two points
$(a+1,-a^2+2a+3)$ and $(a^2+5a+9,-13a^2-25a-15)$
have numerical height determinant $8.783802$. The script verifies
both equations and independence by reductions, and gives numerical
order two over the cubic. The [trace check](CHARACTER-KERNELS.md#from-characters-to-an-order)
separates the primitive part upstairs at −199 and −823.

## The 200 orbits

[The enumerator](../scripts/numerics/rank_ladder/class_theta.py) extends [CMOrbit](../scripts/numerics/rank_ladder/cm_points.py)
and [gross_data](../scripts/numerics/rank_ladder/gross_data.py). The bound is $q<1100$ with $q$
prime, $q\equiv3\bmod 4$, $\chi_{-q}(N)=-1$. The 51, 50, 48 and 51
rows respectively use PARI generator coordinates in lexicographic
order. Independent reduced-form counts, orbit size and the ternary
amplitude check the calculation. The counts are by right-order **type**
in the order of `weights`. Types can combine ideal classes with equal
weight. For $q=3$ the extra units give $\mathrm{aug}(\theta)=3B$.
Every row admits a centre $c$ with $f(c+x)=f(c-x)$. The original
origin needed shifting in 23, 10, 24 and 20 cases respectively.
The saved vector already uses the first such centre.

* `norm` says the vector is a multiple of the group norm.
* For each $p\mid h$, `index_p` tests membership in the image of
  multiplication by the norm of some subgroup of index $p$. Its
  cosets must carry constant values. This is automatic if $h=p$.
  The separate `order_p` tests a subgroup of order $p$.
* `vanishes` tests every **nontrivial** character of $p$-power order.
  Push forward by summing over fibres of the maximal $p$-group
  quotient. The resulting vector must be constant by finite Fourier
  inversion. The trivial character still reads the augmentation.

The following list is exhaustive for the last test within the bound.

| N | p = 3 | p = 5 |
|---|---|---|
| 17 | 139, 283, 503, 643, 907 | 227, 619, 787, 1051 |
| 73 | 31, 59, 307, 331, 379, 431, 643, 743, 751, 907, 971 | — |
| 89 | 23, 83, 499 | — |
| 113 | 59, 107, 379, 431, 499, 907 | 683, 947 |

For example at $(17,503)$ the order-21 orbit gives $[-1]_3$ on
the quotient of order three. Its full vector is nonconstant and
has trivial translation stabilizer. This distinguishes the last
test from both subgroup norm conditions.

## Testing the remaining fixed fields

[Character kernels](CHARACTER-KERNELS.md) describes the exact kernel
lists and the 50 discrepancies. There are 39 vanishing character orbits
across 38 pairs $(N,q)$. The point search includes every one of the
39 reflection fields. **All 38 pairs supply at least the predicted
source divisor** by the exact point tests and the classical argument.
This assertion concerns the *source*, so at $(17,643)$ the divisor is
nine. No assertion of equality with the prediction in the other 37
cases follows.

For the extra rows, $d$ is the kernel index and $F_d$ has degree $d$.
The [theta file](class-field-data/theta.jsonl) supplies the polynomial
in `K_adjoin` and the complete vector in `theta`. The last two columns
refer to the entire Hilbert field and to the predicted order of Ш.

| N | q | h | d | B | Order | Points | Rank | Source divisor | B² |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 17 | 503 | 21 | 3 | -3 | 2 | 3 | ≥2 | 9 | 9 |
| 73 | 59 | 3 | 3 | 3 | 2 | 6 | ≥2 | 9 | 9 |
| 73 | 307 | 3 | 3 | -3 | 2 | 4 | ≥2 | 9 | 9 |
| 73 | 331 | 3 | 3 | 3 | 2 | 4 | ≥2 | 9 | 9 |
| 73 | 379 | 3 | 3 | 3 | 2 | 2 | ≥2 | 9 | 9 |
| 73 | 431 | 21 | 3 | -3 | 2 | 2 | ≥2 | 9 | 9 |
| 73 | 563 | 9 | 3 | 3 | 2 | 4 | ≥2 | 9 | 9 |
| 73 | 643 | 3 | 3 | -3 | 2 | 2 | ≥2 | 9 | 9 |
| 73 | 743 | 21 | 3 | -3 | 2 | 2 | ≥2 | 9 | 9 |
| 73 | 751 | 15 | 3 | -3 | 2 | 1 | ≥2 | 9 | 9 |
| 73 | 751 | 15 | 15 | -3 | 10 | 8 | ≥6 | 9 | 9 |
| 73 | 907 | 3 | 3 | 3 | 2 | 4 | ≥2 | 9 | 9 |
| 73 | 971 | 15 | 3 | -3 | 2 | 3 | ≥2 | 9 | 9 |
| 89 | 83 | 3 | 3 | 3 | 2 | 6 | ≥2 | 9 | 9 |
| 89 | 419 | 9 | 3 | 3 | 2 | 4 | ≥2 | 9 | 9 |
| 89 | 491 | 9 | 3 | -3 | 2 | 5 | ≥2 | 9 | 9 |
| 89 | 499 | 3 | 3 | 3 | 2 | 3 | ≥2 | 9 | 9 |
| 89 | 563 | 9 | 3 | 3 | 2 | 4 | ≥2 | 9 | 9 |
| 113 | 107 | 3 | 3 | 3 | 2 | 5 | ≥2 | 9 | 9 |
| 113 | 379 | 3 | 3 | -3 | 2 | 2 | ≥2 | 9 | 9 |
| 113 | 431 | 21 | 3 | 3 | 2 | 3 | ≥2 | 9 | 9 |
| 113 | 499 | 3 | 3 | 3 | 2 | 4 | ≥2 | 9 | 9 |
| 113 | 683 | 5 | 5 | -5 | 4 | 13 | ≥4 | 25 | 25 |
| 113 | 907 | 3 | 3 | 3 | 2 | 2 | ≥2 | 9 | 9 |
| 113 | 947 | 5 | 5 | -5 | 4 | 16 | ≥4 | 25 | 25 |

For $(73,751)$ the degree-15 search gives more than the separate
cubic search. Take a degree-15 point $R$ and a cubic point $S$ in
the same field. The script checks that $T=\mathrm{Tr}_{15/3}R$
and $S$ are independent, that $\mathrm{Tr}_{15/5}R=0$, and that
$5R-T$ is nontorsion. This last point has both relative traces zero,
so it contributes to the primitive order-15 component. The two
cubic points give a factor nine by inflation. The order-15 component
contributes index one because $\Phi_{15}(1)=1$. The exact rank bound
in degree 15 is six, with numerical order ten. The search does not
yet exhibit the other four predicted independent points.

At $(113,907)$ the last cubic witness came from the 2-descent
coordinate $4x-3=uz^2$. In the basis $1,a,a^2+a-5$ take
$z=(2-2a)/(4+2a+5(a^2+a-5))$ and
$u=(4a^2+7a-13)(16a^2+7a-109)$. The resulting point and the
point with $x=(-a^2-11a+19)/9$ reduce to independent rows at 11 and
17. This is why a search with only small rational denominators can
miss the second direction.

## The ramified control

At level 17, $q=167$ gives $[1,1,1,-3,1,1,1,1,-3,1,1]$ and $B=3$.
Since $h=11$, no class of order three can come from the Hilbert class
field. [The ring class calculation](../scripts/numerics/rank_ladder/cubic_167.py) takes each inert
prime $\ell<500$ prime to 17 with $3\mid\ell+1$. At the level itself
the quaternion algebra is ramified, so the good-prime neighbour
construction does not apply. There are [20 rows](class-field-data/conductors.jsonl).

To have a single origin, start with a maximal-order CM embedding and
move to one $\ell$-neighbour. Its right order contains
$(1+\ell\sqrt{-167})/2$ and misses $(1+\sqrt{-167})/2$. This checks
optimality at conductor $\ell$. Walk the entire cyclic form class group
of order $11(\ell+1)$, checking the period, ideal norms and the
order-11 marginal against the Hecke relation up to permutation.
Group exponents modulo three and sort the three sums. The three are
congruent modulo three **20 times**. In fact two agree by reflection
and their total is $3a_\ell$, forcing the congruence. Exact equality
occurs **twice**.

| ℓ | Sums | Cubic | Numerical order | Points | Residue order |
|---|---|---|---:|---:|---:|
| 59 | −12, −12, −12 | a³+59a−236 | 2 | 0 | 3456 |
| 149 | −10, −10, −10 | a³−a²+348a+2097 | 2 | 0 | 22400 |

The unique cubic in each discriminant search has discriminant
$-167\ell^2$. The numerical second derivatives of the nontrivial
Artin factors are about 55.07 and 322.94. No source divisor beyond one
was certified. The direct boxes have bound 115, the 2-isogenous ones
50, and the extra fractional-ideal search goes to norm 80.

The local cubic extension at $\ell$ is totally ramified. Reduction at
good reduction is onto by Hensel lifting. Its formal kernel is uniquely
3-divisible since $\ell\ne3$, hence contributes no positive cohomology
for the cyclic group of order three. The residue action is trivial.
The local relative first cohomology is therefore
$E(\mathbb F_{\ell^2})[3]$, with ambient order $(\ell+1)^2-a_\ell^2$.
At 59 the characteristic polynomial of Frobenius modulo three is
$T^2-1$, so the obstruction space has dimension two. At 149 the
obstruction space vanishes. This prime has $3\nmid a_{149}$, so it
is outside the usual mod-three Kolyvagin prime test. The bad prime
17 still splits since its generator is rational and prime to the
conductor. Other good primes are unramified.

## Reproduction

For a short check from the repository root, run
`python3 scripts/numerics/rank_ladder/verify_class_fields.py`.
[The verifier](../scripts/numerics/rank_ladder/verify_class_fields.py)
recomputes the character kernels from the saved vectors, checks
the field polynomials and point equations, and replays the exact
reductions and relative traces. This skips enumeration, floating
point calculations and the separate octic upper bound.

From `scripts/numerics/rank_ladder` with PARI, cypari2, NumPy and
SciPy installed, run the following commands with assertions enabled.

```sh
python3 class_theta.py 1100 > /tmp/workshop-theta.txt
python3 capitulation.py --analytic
python3 capitulation.py --additional < /tmp/workshop-theta.txt
python3 class_orders.py
python3 class_orders.py --additional < /tmp/workshop-theta.txt
python3 cubic_167.py
python3 ramified_orders.py
python3 octic_643.py
```

The two `--additional` runs also accept the saved JSONL as input. The
scripts read only lines starting with `{` from the theta output.
[capitulation.py](../scripts/numerics/rank_ladder/capitulation.py) checks irreducibility,
field discriminants, Galois order and the unramified cyclic subgroup
for the Hilbert fields. For the torsion check at level 17 the irreducible
3-division polynomial has degree four and the 5-division polynomial
degree twelve. These cannot have roots in degrees 6 or 18 for three,
or degree 10 for five. The independent inert-prime tests are in
[Character kernels](CHARACTER-KERNELS.md).

The primary search uses $x=\sum u_i b_i/d^2$ with $d=1,2$ and the
saved coordinate bound. The basis is powers of $a$ for unramified
cubics and PARI's integral basis otherwise. Degree-one residues sieve
out nonsquare ordinates. The scripts check retained points on the
original curve after any 2-isogeny or chord operation. An optional second
search uses LLL-reduced bases of $J^{-2}$ for integral ideals $J$
up to `ideal_norm_bound`, coordinate bound 12, and the 2-isogenous model
as well. This allows denominators which are not rational ideals.

In the [points file](class-field-data/points.jsonl) each `proof` gives a
prime $l$, one reduction $[t,a\bmod t,\#E(\mathbb F_t)]$ excluding
$l$-torsion and several rows with these same three entries followed
by the coordinates on the points. Here $l$ divides each row's order
exactly once. Multiply by the order divided by $l$, then use the first
nonzero image as generator. The independent rows give a rank bound.
The witness prime need not equal the prime in the cohomology calculation.

The [numerical transcript](class-field-data/orders.txt) is separate.
[class_orders.py](../scripts/numerics/rank_ladder/class_orders.py) uses one Rankin factor per
nontrivial inverse-character pair through the given quotient, with
the base rational factor nonzero. Reduced forms count ideals of each
norm modulo the two units. The Dirichlet series uses the correction
$L^{(N)}(2s-1,\chi_{-q})$, conductor $(Nq)^2$, archimedean shifts
$0,0,1,1$ and sign $+1$. The cut is $18Nq$, with $10^{-10}$ as a
numerical zero threshold. Direct PARI evaluations over four cubics
provide checks on the Artin factorization.

[ramified_orders.py](../scripts/numerics/rank_ladder/ramified_orders.py) omits the conductor prime
from both series. Put $C=Nq\ell^2$ and $z=4\pi\sqrt{n/C}$. Splitting
the Mellin integral at its symmetry point gives the central weight
$zK_1(z)=\int_z^\infty wK_0(w)\,dw$. The second derivative of the
normalized completed function inserts $4\log^2(w/z)$ into the integral.
The script evaluates this by two integrations in $\log z$ and removes
the gamma and conductor factors. The two cutoffs show the residual
central values decreasing to about $2\cdot10^{-9}$ and $4\cdot10^{-6}$.
These estimates have no certified error bounds. The largest run uses
63,028,639 coefficients and reserves a large PARI stack. No floating
value is asserted.

[octic_643.py](../scripts/numerics/rank_ladder/octic_643.py) runs `bnfcertify`, which can take
several minutes. The [certificate output](class-field-data/octic.txt)
belongs to the independent [3-descent argument](CLASS-FIELD-POINTS.md#4-why-643-separates-the-predictions).
