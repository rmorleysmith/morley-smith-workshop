# The first conductor pair and the first raised pair

[Fixed reciprocity for both pairs](FIRST-RECIPROCITY.md) · [Fibre coefficients and all 16 cubic checks](RING-CLASS-COEFFICIENTS.md)

[Arithmetic layers](ARITHMETIC-LAYERS.md) · [Hypotheses at three](DEFINITE-SOURCES.md) · [Rank ladder](RANK-BEYOND-THREE.md) · [Ledger](STRUCTURES.md) §§1.114, 1.253, 1.316, 1.349, 1.372, 1.454–1.469

[Two passes](TWO-PASSES.md) · [Cubic origins](CUBIC-ORIGINS.md) · [Secondary descent](SECONDARY-DESCENT.md)

A pair of primes can change **two different orders**. Write $\lambda(m,Q)$
with $m$ the conductor of the quadratic order and $NQ$ the discriminant
of the quaternion algebra. At the root both parameters are one. With
$D=-q<-4$ the chosen root normalization is $B=A/2$.

| Quantity | Where to compute it | Status |
|---|---|---|
| $\lambda(\ell r,1)$ | New CM points on the original class list | Lean constructs the walks and proves reflection and invariance of the unit test. Exact numerical tests at 17. |
| $\kappa(m,t)$ for $m=1,\ell,r,\ell r$ | Four classes at one auxiliary signed prime | Finite reciprocity conditions specified in Lean. Existence open. |
| $\lambda(1,t_1t_2)$ | New quaternion order of discriminant $Nt_1t_2$ | A unit follows conditionally at root valuation one. No explicit raised order or eigenform constructed here. |

The two pairs may even have different primes. The passage between them
goes through a nonzero Selmer class. No equality of their periods is used.

## 1. Arithmetic on the original list

[DerivedIdeal](../tau-track/TauTrack/Corners/InertTwists/DerivedIdeal.lean)
starts with a left ideal $I$ representing the oriented CM class. A neighbour
$J_\ell$ between $\ell I$ and $I$ has index $\ell^2$ and is stable under the
left order. For distinct primes the sum of the neighbours is $I$, so
$J_\ell\cap J_r$ has index $(\ell r)^2$. Its label is obtained from the
existing completeness theorem for the list.

[DerivedCycle](../tau-track/TauTrack/Corners/InertTwists/DerivedCycle.lean)
uses $\ell+1$ distinct neighbours walked by right multiplication by
$u+v\omega$ modulo $\ell I$. If $\omega$ preserved a neighbour the walk
would stop. Thus $n\omega$ preserves it exactly when $\ell\mid n$.
On the intersection the condition becomes $\ell r\mid n$. This gives the
conductor inside the given quadratic order.

[DerivedHecke](../tau-track/TauTrack/Corners/InertTwists/DerivedHecke.lean)
and [DerivedRow](../tau-track/TauTrack/Corners/InertTwists/DerivedRow.lean)
count translates in a norm shell. Each destination count is bounded by
the corresponding Brandt entry. Equality of the row totals forces equality
entry by entry. [DerivedFamilies](../tau-track/TauTrack/Corners/InertTwists/DerivedFamilies.lean)
supplies the prime eigenvalue identity at all four original levels.
For $F=w\psi$, tabulate its value $f_A(i,j)$ on the intersection of
neighbours at step $i,j$ over a positive CM class $A$.

$$
\sum_j f_A(i,j)=a_r F(J_{\ell,i}),\qquad
\sum_i f_A(i,j)=a_\ell F(J_{r,j}).
$$

[DerivedPair](../tau-track/TauTrack/Corners/InertTwists/DerivedPair.lean)
proves these integral identities. Take $d$ dividing all four of
$\ell+1,r+1,a_\ell,a_r$. The two margins vanish modulo $d$. Hence
[the mixed moment](../tau-track/TauTrack/Corners/InertTwists/DerivedMoment.lean)

$$
L=\sum_A\sum_{i,j}ij f_A(i,j)\pmod d
$$

is unchanged under independent shifts of the two origins over each class.
Changing the generators uniformly across classes multiplies it by a unit.
[Pair.derived](../tau-track/TauTrack/Corners/InertTwists/DerivedTrace.lean)
takes this trace. [The walk construction](TWO-PASSES.md#1-the-walks-and-the-symmetry-are-now-theorems)
now proves existence with common generators and independence of the
unit test from all admissible choices. Identifying this walk with the
Galois action on ring-class points remains arithmetic work. The case
$D=-3$ requires the extra unit quotient.

## 2. Every square at three

Let $C_{xy}$ sum the entries with $i\equiv x,j\equiv y\bmod 3$ over all
classes. [Pair.every_square](../tau-track/TauTrack/Corners/InertTwists/DerivedThree.lean)
proves, for **every** $x,y\in\mathbb F_3$,

$$
C_{xy}-C_{x+1,y}-C_{x,y+1}+C_{x+1,y+1}=L.
$$

Indeed $\mathbf1_{i=x}-\mathbf1_{i=x+1}=i+1-x$ in this field.
Multiply the two such expressions and sum. All terms except $ij$
disappear by the margins. This explains the repetition and its limit.
A difference of two adjacent indicators is no longer affine over
$\mathbb F_5$. The identity modulo three alone cannot determine a digit
modulo nine. [Higher differences](TWO-PASSES.md#2-every-origin-every-prime)
recover the mixed moment at every prime, with order $p-2$ on each
axis. [The cubic coefficient](CUBIC-ORIGINS.md) has a different
dependence on the origins.

At 17, $F=(3,-1)$ is four times the exceptional-class indicator minus
one. The constant contributes equally to every bin and $4=1\bmod 3$.
For $D=-139$, $(\ell,r)=(179,197)$ the exceptional counts are

$$
\begin{pmatrix}2931&3027&2934\\2983&3108&3017\\2954&3021&2917\end{pmatrix}.
$$

The top left square gives $2931-2983-3027+3108=29\equiv2$.
This is a four-entry certificate **given the counts and Hecke relations**.

### Reproduction

Run `python scripts/check-derived-pairs.py --deep` in the NumPy and
cypari2 environment. The [script](../scripts/check-derived-pairs.py) uses
the workshop's [CM orbit implementation](../scripts/numerics/rank_ladder/cm_points.py)
and follows the rank-ladder team's `derived_regulator.py` on
`probe/rank-beyond-three-2`. It aligns the sign to the Lean model,
checks the CM counts, primality, inertness, traces, both integral margins
up to cyclic translation, both singleton reflections and moments, simultaneous
reflection of the full grids up to translations and the mixed moment
at every residue origin. The table records exact computations outside Lean.
The residue depends on the generator convention. Its being a unit does
not.

| $D$ | $B$ | $\ell,r$ | $a_\ell,a_r$ | $d$ | $L$ | $h$ | $p\mid h$ |
|---:|---:|---:|---:|---:|---:|---:|:---:|
| −139 | −3 | 53, 59 | 6, −12 | 3 | 0 | 3 | yes |
| −139 | −3 | 179, 197 | 12, −18 | 3 | 2 | 3 | yes |
| −167 | −3 | 41, 53 | −6, 6 | 3 | 2 | 11 | no |
| −199 | 3 | 41, 59 | −6, −12 | 3 | 2 | 9 | yes |
| −283 | −3 | 47, 359 | 0, 0 | 3 | 2 | 3 | yes |
| −227 | −5 | 149, 199 | −10, −20 | 5 | 4 | 5 | yes |
| −139 | −3 | 179, 227 | 12, −24 | 3 | 2 | 3 | yes |
| −167 | −3 | 41, 59 | −6, −12 | 3 | 1 | 11 | no |
| −199 | 3 | 41, 137 | −6, −6 | 3 | 2 | 9 | yes |
| −283 | −3 | 53, 359 | 6, 0 | 3 | 2 | 3 | yes |
| −227 | −5 | 149, 499 | −10, −40 | 5 | 1 | 5 | yes |
| −139 | −3 | 197, 1061 | −18, −18 | 9 | 4 | 3 | yes |
| −139 | −3 | 197, 1187 | −18, 0 | 9 | 6 | 3 | yes |
| −199 | 3 | 197, 593 | −18, 18 | 9 | 0 | 9 | yes |
| −283 | −3 | 197, 359 | −18, 0 | 9 | 6 | 3 | yes |
| −283 | −3 | 197, 593 | −18, 18 | 9 | 3 | 3 | yes |

## 3. How a unit would force a lower bound

[DerivedLower](../tau-track/TauTrack/Corners/InertTwists/DerivedLower.lean)
contains the finite implication. Assume $v_p(B)=1$, $p$ odd and $q\ne3$.
The root is zero mod $p$. If conjugation permutes the CM classes and
reflects each axis up to a shift, each singleton moment equals its own
negative. The shift contributes zero by the one-axis Hecke sum.
`single_zero` proves vanishing under this reflection hypothesis.
`Positive.singles` now supplies it in all four families.

The next argument is useful **before** assuming any raised realization.
Work in $H^1(K,E[p])$. Supply a nonzero class $d_0$ satisfying the
Kummer condition away from $\ell$. This relaxed class is a separate
duality input. Choose a large auxiliary signed site $t$ detecting it.
For such sites `Patch.supply` asks for a finite reciprocity square.
Here are the steps of `Square.residual`.

1. Suppose the residual Selmer group is zero. The class at conductor
   one is Kummer away from $t$. Its signed boundary at $t$ is a unit
   times the root, hence zero. Exactness on the ordinary line makes it
   Kummer there too. Thus the class is zero.
2. At conductor $\ell$ or $r$, the new singular coordinate equals
   a finite coordinate of that zero class. The signed boundary at $t$
   vanishes by the corresponding singleton. Both classes are zero.
3. Apply the same edge comparison twice at conductor $\ell r$. The
   top class is Kummer at both conductor places. Transversality kills
   both local pairings with $d_0$. The reciprocity sum now leaves only
   the product of the nonzero reading of $d_0$ and a unit times $L$ at
   $t$. This contradicts $L$ being a unit.

`Comparison` specifies the kernel of the singular map. The square takes
the comparison maps, projected boundary formulas, local vanishing and
the reduced reciprocity sum as inputs. Deriving these maps and equations
from local Tate pairings and actual Shimura-curve classes is open.
`Model.residual_of_patch` uses signed detection and the geometric twist
map to deduce $\#\mathrm{Sel}_p(W)\ne1$.

With an arithmetic `Realization` at $k>1$ and even root jumps,
`Pair.raised_of_unit` then gives `RaisedAt R 1`. Combining with
`Model.lowerAt` supplies the predicted lower divisor $p^2$.
This route bypasses the auxiliary-field `hpnt` question. It provides
neither an unconditional class nor an equality of the two towers.

[Two passes](TWO-PASSES.md) now gives a shorter route to the lower
divisor. A second pair with a supplied seed can provide the relaxed
class. Reusing the first survivor at another detecting site gives the
second factor of $p$ directly. The version with actual Tate pairings
still needs signed response classes.

## 4. The finite and patched statements

[Sweeting v3, Definition 6.2.5](https://arxiv.org/pdf/2012.11771v3#page=30)
and Proposition 6.2.7 are the numbering used in the original rank probe.
In the 94-page author version use [Definition 5.3.4](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=51)
and [Proposition 5.3.9](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=52) for the finite derivative and
parity. [Proposition 5.3.13](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=54) treats **patched** classes.
It compares adjacent conductor indices and separately compares the
boundary or localization at a signed raising prime with the relevant
period. The bipartite system varies $Q$ at fixed $m$.
[Section 8.2](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=73) inspired the dual-class argument above.
Neither this comparison nor [Theorem D](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=4) is used as a
theorem giving the finite square at every detecting prime.

At $p=3$ the finite Lean implication still requires the stated inputs.
The [source conditions](DEFINITE-SOURCES.md#2-why-73-and-89-behave-differently-at-three)
include ordinarity in ♢. At 17 and 73 the trace at three is zero.
Invoking [Hypothesis 8.5.4](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/2334/files/2026/06/kolyvagin-conj.pdf#page=80) would add another arithmetic
assumption. Kim's prime condition excludes three. We found no direct
application giving `hpnt` or the finite square at these nonordinary
examples.

## 5. What can be reused at raised levels

[DefiniteLocal](../tau-track/TauTrack/Corners/InertTwists/DefiniteLocal.lean)
constructs signed projectors from deep Kolyvagin places. The two trace
congruences allow either sign. [DefiniteLocalTower](../tau-track/TauTrack/Corners/InertTwists/DefiniteLocalTower.lean)
and [DefiniteLocalCount](../tau-track/TauTrack/Corners/InertTwists/DefiniteLocalCount.lean)
choose one sparse signed family that preserves the order of each global
class at arbitrarily large sites. The proof uses countability of
continuous cocycles and a diagonal choice. This gives detection on all
modified groups. The projected duality, cyclic image and compatibility of
these choices with arithmetic classes still need proofs.

[DefinitePrecision](../tau-track/TauTrack/Corners/InertTwists/DefinitePrecision.lean)
reduces the realization precision to $k=m+1$ for $m=v_p(B)$.
Every strict filtration step costs at least two units of length by root
parity. Rigidity allows only $2m$ in all. A stationary step forces all
later steps to be stationary, so the whole primary group is already seen.
At $m=1$ even one nonzero residual Selmer class suffices under these
hypotheses. The conductor derivative used above only needs precision one.

### Where the Steinitz analogy stops

[STRUCTURES §§1.29–1.30](STRUCTURES.md#130-frames-as-module-maps-blocks-split-in-every-genus-3-dec-2026)
and [CS-FRAMES §11.12](CS-FRAMES.md#1112-every-genus-in-lean-and-the-commutative-algebra-behind-it-3-dec-2026)
distinguish local generators from global ideal classes. In the raised
problem the observable is the depth of a period at **one prime**.
Changing a local generator by a unit preserves that depth. No generator
simultaneously valid at all primes is needed.

Here is the local question that remains. Take the row space $V$ on
ideal classes over $\mathbb F_p$. Kill the rows of $T_\ell-a_\ell I$
for every selected operator, including the signs at the new primes.
Can one vector generate the resulting quotient? Every selected operator
already acts there by its prescribed scalar. A column eigenfunction
is precisely a linear functional on this quotient. Thus two independent
eigenfunctions obstruct generation, and a primitive lift at positive
precision rules out the zero quotient.

[Raised.cyclic_iff](../tau-track/TauTrack/Corners/InertTwists/RaisedUniqueCyclic.lean)
proves the equivalence to residual multiplicity one. The pairing here
is ordinary row against column, so even at three we never identify
these two spaces using inverse stabilizer orders.
[Rows.finite_test](../tau-track/TauTrack/Corners/InertTwists/RaisedUnique.lean)
shows that some finite set of rows suffices whenever the test holds.
It gives no bound on the required Hecke indices.

A possible arithmetic route is to show that the localized **dual**
Brandt module is free of rank one over the corresponding signed Hecke
algebra. Reduction at its residual character would then give the required
generator. This requires identifying the character ideal with the
relations used here. Steinitz theory for Dedekind domains by itself does
not establish local freeness for a Hecke algebra with congruences.
Even a positive answer still requires existence of the primitive
eigenfunction at the requested precision. The comparison of periods
also requires alignment of the CM orbits.

Once that lift exists, [Raised.free_line](../tau-track/TauTrack/Corners/InertTwists/RaisedUniqueFree.lean)
proves a precise freeness result **over the coefficient ring**. One
coordinate $i$ identifies the entire space of solutions with
$\mathbb Z/p^n$ for every $n$ up to the raised precision, even
including the extra digit when $p=q=3$. If a solution vanishes at $i$,
residual uniqueness forces every entry to be divisible by $p$.
Dividing preserves the zero coordinate and repeats the argument at
precision $n-1$. Conversely the primitive lift, scaled by the inverse
of its $i$-th entry, supplies the solution with coordinate one.

### Other comparisons to test

The rows in [the fifth jump](FIFTH-PEAK.md) describe a primary group.
A cyclic kernel suggests the interlacing in a Hall algebra Pieri rule.
The prime sorting those sublattices would have to be the coefficient
prime $p$. Hecke operators at the two auxiliary primes count different
indices. This observation gives no identification of the two actions.
Likewise the existing deep Heegner classes and `kolyvaginInv` concern a
different system. Neither equality of the partitions nor the higher odd
extensions of [BeyondTriples](../tau-track/TauTrack/Corners/InertTwists/BeyondTriples.lean)
has been assumed here. The coefficient ring throughout this argument is
the rational eigenline's $\mathbb Z/p^k$. A Dedekind coefficient version
would require localizing the modules and comparing ideals.

## 6. Reading Tate's quotient from a tower

[Definite tower](DEFINITE-TOWER.md) · [Twist witness problem](CORNERS-SHA-AMPLITUDE-3.md#5-the-tower-witness-at-level-11-d²-not-reached) · [Quaternary criterion](../tau-track/TauTrack/Corners/InertTwists/QuaternaryDatum.lean)

### What matches

[DefiniteWitness](../tau-track/TauTrack/Corners/InertTwists/DefiniteWitness.lean)
proves `datum11a1_matches` and `datum37b1_matches` using the existing
[11a1](../tau-track/TauTrack/BSDBridge/Main.lean) and
[37b1](../tau-track/TauTrack/HeegnerDenom/StrongBSD37b.lean) strong BSD results.
The original predicate reads only the rank and leading coefficient.
The new test also checks the stored witness.

* `QuaternarySum.Realizes` requires equality of the **entire** rank-zero witness
  with the tower built from a specified finite lattice sum and its arithmetic
  certificate. This fixes the lift in every genus, the genus-two coefficient
  function, the constant and the admissible family.
* `QuaternarySum.Matches` requires this identification, arithmetic rank zero,
  finite $Ш$ and the central identity with Tate's quotient in place of
  $L(f,1)$ at one admissible negative fundamental discriminant with nonzero
  principal coefficient. The auxiliary twist is then nonzero. Cancelling
  its central value and the square root recovers the leading coefficient.
* `QuaternarySum.matches_iff` gives exactly realization **and** original
  matching. Both conditions hold for the original 11a1 and 37b1 data.
  The proofs use the three level-eleven and four level-37 lattices respectively.
  These are consequences of previous strong BSD proofs, with new information
  about the specific witnesses.

### A level-eleven test before raising the level

[DefiniteWitnessGenus](../tau-track/TauTrack/Corners/InertTwists/DefiniteWitnessGenus.lean)
uses the two matrices of [the existing 37a genus-character test](../tau-track/TauTrack/GrossZagier/BochererBridge.lean)
at $-15=(-3)\cdot5$. The factor $-3$ makes 11 inert. The signed functional
is the difference of the two coefficients, each divided by two. The
quaternionic representation counts in the level-eleven order and ideal bases
are certified by finite boxes in Lean.

| Matrix | $O_1$ | $O_2$ | $I_{12}$ |
| --- | ---: | ---: | ---: |
| $T_1=(2,1,8)$ | 16 | 36 | 0 |
| $T_2=(4,1,4)$ | 0 | 0 | 24 |

Here $(a,b,c)$ denotes the symmetric matrix with diagonal $a,c$ and off-diagonal $b$.
For weights $(xu,yv,xv+yu)$ the signed functional is exactly

$$P((x,y),(u,v))=2(2x-3y)(2u-3v).$$

Thus the genus-two test recovers the very same linear coordinate as
[Gross's genus-one decomposition](../tau-track/TauTrack/GrossZagier/Brandt11.lean).
In Lean, `grossTheta11_eq_genus_neg15` gives

$$\Theta_{\rm Gross}(x,y)=\tfrac65(x+y)^2 E_{11}
 +\frac{P((x,y),(x,y))}{10} f_{11}.$$

For $(1,-1)$ the diagonal period is 50. But genus-one cancellation forces
$a+b+c=4a+6b=0$ for weights $(a,b,c)$, already from the constant term and
first shell. Thus the weights are proportional to $(3,-2,-1)$, the product
of $(3,2)$ with $(1,-1)$. The first vector kills the period. In the existing
11a normalization both coefficients are $-2$. Every reweighting of these
three lattices with zero boundary has zero signed period here.

This separates two roles. The signed diagonal period detects the cusp
projection. Its diagonal input fails the boundary test. The calculation
rules out this particular nonzero period from constant reweightings with
zero boundary. It leaves open weights on individual representations, shifted
lattices and other discriminants or levels.

### Which discriminant?

For $g=f\otimes\chi_{-q}$ the tower requests the **principal** coefficient
at an auxiliary negative fundamental discriminant $D'$ and the product
$L(g,1)L(g\otimes\chi_{D'},1)$. The calculation above tests an **orbital**
sum. Relating the two requires a further identity.

If $D'=(-q)d$ with the two factors coprime fundamental discriminants,
the second character is $\chi_d$ away from $q$ but vanishes at $q$.
For instance $\chi_{-3}\chi_{-15}$ differs from $\chi_5$ at 3. The
local Euler factor needs tracking. If $q\nmid D'$, taking $d=(-q)D'$
instead gives $(-q)d=q^2D'$, the discriminant of a conductor-$q$ order.
These elementary checks guide the next test. No comparison of twisted
central values or construction of the $Nq^2$ witness follows yet.
