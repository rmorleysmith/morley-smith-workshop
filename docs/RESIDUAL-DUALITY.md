# Which local line comes from global classes?

For the [quadratic lower bound](QUADRATIC-LOWER.md), a primitive pair
comes with two prescribed rational primes. A nonzero residual class
satisfying the local conditions away from those primes suffices.
Here is what can be done when we are free to choose auxiliary primes
but have to return to the prescribed pair.

**Main calculation.** Let $W$ be one of the twists, $p$ odd, and write
$R(S)$ for the group of global $W[p]$ classes satisfying the usual local
point condition outside a finite set $S$ of rational finite places.
Thus $R(\varnothing)$ is the ordinary rational $p$-Selmer group.
If it is nonzero, we already have the required class for every $S$.
In the remaining case assume $R(\varnothing)=0$.

Let $v$ be an admissible prime of good reduction. Let $F$ consist of
$n$ other such primes, each with a witness $R(\{r\})\ne0$ of its own.
Put $D_v=\operatorname{loc}_v R(\{v\})$. With orthogonality in local
cohomology, [SupportedSites.orthogonal_balance](../tau-track/TauTrack/Corners/InertTwists/OrthogonalBalance.lean) gives

$$
\boxed{\quad \#R(F\cup\{v\})\,\#D_v^\perp=p^{n+2}.\quad}
$$

| Image at the prescribed prime | $\#D_v^\perp$ | $\#R(F\cup\{v\})$ | Contribution of $v$ |
|---|---:|---:|---|
| Zero | $p^2$ | $p^n$ | No gain |
| A null line | $p$ | $p^{n+1}$ | One new independent class |

These are the alternatives left by the checked argument. The usual global
duality theorem predicts the second row. The first row describes the
precise obstruction still to exclude in Lean. For example at $p=3$
with two auxiliary primes the candidates are 9 and 27. The respective
orthogonal counts are 9 and 3. Both products are 81. Repeating the
auxiliary construction alone can never distinguish them.

## 1. The plane and its two axes

Write $H_v=H^1(\mathbb Q_v,W[p])$, with Kummer subgroup $U_v$.
For a Kolyvagin place at any positive depth, Frobenius on the residual
torsion squares to one and is neither scalar sign. The index-two
subgroup acts trivially. Choosing $x$ with $\Phi x\ne-x$ gives a
nonzero invariant $x+\Phi x$, and $\Phi\ne1$ makes the invariant
subgroup proper. Thus [rational_torsion_line](../tau-track/TauTrack/Corners/InertTwists/FrobeniusLine.lean) gives
$\#W(\mathbb Q_v)[p]=p$. Good reduction and $v\nmid p$ identify
the Kummer condition with the unramified one. The local Euler count
and [rational_site_plane](../tau-track/TauTrack/Corners/InertTwists/SitePlane.lean) give

$$
\#H_v=p^2,\qquad \#U_v=\#(H_v/U_v)=p.
$$

Swapping two degree-one classes contributes a minus sign in the cup
product. Swapping the two inputs of the Weil pairing contributes
another. [TateSymmetry](../tau-track/TauTrack/Corners/InertTwists/TateSymmetry.lean) proves this cancellation on
the actual local Tate pairing $B$. Both $U_v$ and $D_v$ are isotropic,
by Kummer isotropy and global reciprocity respectively. Perfection
gives $\#D_v\#D_v^\perp=p^2$. It follows that

$$
D_v=D_v^\perp\quad\Longleftrightarrow\quad D_v\ne0
\quad\Longleftrightarrow\quad \#D_v^\perp<p^2 .
$$

See [SitePlane.duality_iff](../tau-track/TauTrack/Corners/InertTwists/SiteDuality.lean) and
[SitePlane.orthogonal_test](../tau-track/TauTrack/Corners/InertTwists/OrthogonalBalance.lean). This equivalence
does not require vanishing of the ordinary Selmer group. A nonzero
ordinary class can localize to zero at $v$, so one must keep track of
the image. [SitePlane.residual_iff](../tau-track/TauTrack/Corners/InertTwists/ResidualDuality.lean) gives the exact
alternative for $R(\{v\})\ne0$.

There are $p+1$ projective directions in the plane. Choose $0\ne u\in U_v$,
normalize $t$ by $B(u,t)=1$, and put $y=t-B(t,t)u/2$. Then

$$
B(au+by,au+by)=2ab.
$$

[SitePlane.axes](../tau-track/TauTrack/Corners/InertTwists/SiteAxes.lean) constructs this linear equivalence. The
two null directions are $b=0$ and $a=0$. When $R(\varnothing)=0$,
a global reading on the Kummer axis must vanish, since restoring the
condition gives an ordinary class. [SitePlane.global_axis](../tau-track/TauTrack/Corners/InertTwists/GlobalAxis.lean)
shows that $D_v$ is zero or fills the entire second axis.

## 2. Why auxiliary primes can be removed

For $r\notin S$ map $R(S\cup\{r\})$ into the **singular quotient**
$H_r/U_r$. The kernel is exactly $R(S)$. If $R(\varnothing)=0$,
any nonzero class in $R(\{r\})$ has nonzero image. One such class
generates the quotient of order $p$. This works for every $S$ avoiding
$r$ because the same class still satisfies all required conditions.
Iterating [SitePlane.insert_count](../tau-track/TauTrack/Corners/InertTwists/RelaxSpace.lean) gives, for $F$ disjoint
from $S$,

$$
\#R(F\cup S)=p^{\# F}\#R(S).
$$

For $S=\{v\}$ localization is injective under the vanishing assumption.
Substitute $\#R(\{v\})=\#D_v$ and use the orthogonal count to obtain
the boxed identity. [SupportedSites.comparison](../tau-track/TauTrack/Corners/InertTwists/SupportedSites.lean)
proves that any strict gain over $p^n$ gives the full comparison.

The next implication needs **no vanishing hypothesis**. Suppose
$x\in R(F\cup S)$ and a component at some $v\in S$ survives in
$H_v/U_v$. Then $R(S)\ne0$. Indeed if $R(S)=0$, the ordinary group
vanishes, and both $R(F)$ and $R(F\cup S)$ have order $p^n$. Inclusion
forces equality, contradicting the singular reading. This is
[SupportedSites.singular](../tau-track/TauTrack/Corners/InertTwists/SupportCount.lean). Equivalently one can think
of cancelling each unwanted component by a multiple of its own
witness. The proof uses cardinalities, so it need not choose those
multiples.

## 3. Where witnesses come from

For levels $17,73,89,113$, take a prime $q\equiv3\bmod4$ with the
level a nonsquare modulo $q$, and the model $t^2-4n=-q$ used by
[FourNonvanishing](../tau-track/TauTrack/Corners/InertTwists/FourNonvanishing.lean). Its trace result supplies
a nonzero coordinate $2b$ with $b$ odd. Fix any odd prime $p$.

* [RelaxedDescent](../tau-track/TauTrack/Corners/InertTwists/RelaxedDescent.lean) reflects the local conditions
  outside a prescribed set across the quadratic extension. Odd order
  makes the local degrees harmless. A nonzero relaxed class with
  higher coefficients gives a nonzero one at level $p$ under the
  residual image hypothesis supplied by the family.
* [residual_of_singleton](../tau-track/TauTrack/Corners/InertTwists/ResidualTransfer.lean) descends a nonzero
  singleton of a negative-sign system. Its conjugation sign is
  positive. No primitivity of this auxiliary derivative is needed.
  Its field and coefficient depth disappear from the conclusion.
* [detects_iff_residue](../tau-track/TauTrack/Corners/InertTwists/ResidueMiss.lean) tests the bottom at depth $m+1$
  on the finite residue curve. For the doubled system the test is
  $\overline{2y_K}\notin p^{m+1}\widetilde W(k_w)$ at the place
  $w$ over the rational prime. A successful reading forces a nonzero
  singleton by the derivative edge identity.
* [exists_site_duality](../tau-track/TauTrack/Corners/InertTwists/DetectDuality.lean) uses simultaneous Chebotarev.
  If an ordinary class is available, detect it at the same prime as
  the bottom. Otherwise use descent of the singleton. Its rational
  localization cannot vanish, since that would restore the omitted
  condition. [TraceWitness.with_duality](../tau-track/TauTrack/Corners/InertTwists/ResidueSource.lean) allows any
  finite exclusion list.

[TraceResult.infinitely_many_comparisons](../tau-track/TauTrack/Corners/InertTwists/FreshComparison.lean) now supplies
infinitely many rational comparison primes for every odd $p$.
[TraceResult.supported_sets](../tau-track/TauTrack/Corners/InertTwists/SupportCount.lean) chooses any finite number
of them outside a prescribed support, even with a common admissibility
depth above any given threshold. The equality $D_v=D_v^\perp$ is
**residual** throughout. Increasing admissibility does not directly
lift that equality to higher coefficients.

For the [trace lattice](ODD-TRACES.md), let $B=A/2$ and fix any
nonzero $z\in I$. At each odd $p$ with $p^{v_p(|B|)+1}\mid |z|$ use
the test above at exactly $m=v_p(|B|)$. The existence of such a source
and place at each of these finitely many primes is equivalent to
$2B\in I$ by [TraceResult.residue_test](../tau-track/TauTrack/Corners/InertTwists/FreshComparison.lean). The test on
a given residue curve is finite. The search for suitable sources and
places has no bound here. A witness at greater depth may already
vanish at the required smaller depth.

## 4. Returning to the derivative pair

Fix a complete source with $q$ unramified and trace of exact depth
$m$. Suppose the two-prime derivative point is indivisible by $p$
at working modulus $p^{m+1}$. Write $S$ for its rational support.
Each of the following suffices for
$\#\text{Ш}(W/K)[p^{m+1}]=p^{2m}$.

1. The one-prime comparison at either prescribed site, or a successful
   residue test there from another eligible source at any depth.
2. One global class allowed to fail at $F\cup S$, singular at either
   prescribed site, with each prime of $F$ separately witnessed.
3. More than $p^{\#F}$ classes on that union.

Here $F$ is disjoint from $S$. See [ReadySource.quadratic_of_site](../tau-track/TauTrack/Corners/InertTwists/PrescribedSites.lean),
[ReadySource.quadratic_of_repair](../tau-track/TauTrack/Corners/InertTwists/PrescribedSites.lean) and the
contrapositive of [ReadySource.shortfall_count](../tau-track/TauTrack/Corners/InertTwists/PrescribedSites.lean).
At the predicted depth the count criterion and the
[negative residual bound](NEGATIVE-SELMER.md) feed
[ReadySource.chain_of_gain](../tau-track/TauTrack/Corners/InertTwists/PrescribedSites.lean) and the original
[primewise criterion](../tau-track/TauTrack/Corners/InertTwists/QuadraticTest.lean). Existence of primitive pairs
with the required readings, the negative test and the trace lattice
relation are still arithmetic inputs.

**Next construction to test.** Fix one original prime $v$ before
choosing an auxiliary prime $r$. Seek a class singular at $v$ with
exceptions confined to $\{v,r\}$. One candidate is to work over a
field stabilizing an injection $\mu_p\hookrightarrow W[p]$, try to
represent a prime over $v$ by a prime over $r$ in the same ray class,
and transfer the resulting Kummer class. This would require compatible
prime selection, a surviving singular component after transfer, and
checks at $p$ and the bad primes. None of those steps is assumed
in the results above.

## 5. Geometric look-back

At $p=3$ the four directions have the same cardinality as the vertices
of the level-three [Platonic map](../tau-track/TauTrack/Corners/Integers/Platonic.lean).
The pairing singles out two of them. A tetrahedral action preserving
that distinguished pair cannot be transitive on all four. The
[geodesic splitting](../tau-track/TauTrack/SiegelNoether/NoetherBlockSplitting.lean)
concerns a real symmetric space. Here a line has $p$ points, and
gluing means restoring local point conditions by taking kernels.
A CW realization would require extra data.

The [mass calculations](VOLUMES-PACKAGE.md) and
[completeness argument](../tau-track/TauTrack/MassFormula/UniformComplete.lean)
suggest checking the contribution left after accounting for known
classes. Lattice genus mass weights classes by inverse automorphism
order. The boxed formula counts group elements with weight one.
No orthogonal Tamagawa volume enters it. The
[weighted Gross projection](../tau-track/TauTrack/Corners/Simplex/GrossLine.lean)
takes place in a different pairing. An application here would need
a map carrying that projection to a nonzero singular component.

The [Serre derivative](../tau-track/TauTrack/SerreDerivative/Basic.lean)
acts on modular forms. A [ray class contour formula](../tau-track/TauTrack/S75/RayExplicit.lean)
uses a completed complex function. The duality required here concerns
global and local Galois cohomology. The comparison target is the
one-place case of the orthogonal complements in
[Rubin's lectures, Theorem 1.10.2](https://www.math.uci.edu/~krubin/oldcourses/09.234/lectures.pdf#page=17).
The proof uses Tau Ceti's local duality, graded cup product,
annihilator counts and global reciprocity. It does not invoke a general
Poitou–Tate equality.
