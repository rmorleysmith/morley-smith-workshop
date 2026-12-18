# One prescribed prime and two auxiliary primes

Start with one of the [four twist families](DERIVATIVE-KERNELS.md).
Let $p$ be odd, $K$ the imaginary quadratic source field and $W$ the
twist over $\mathbb Q$. Assume a complete ready source, the local
family hypotheses and $q$ unramified in $K$. At working depth
$p^{m+1}$ assume the base point is outside $p^{m+1}W(K)$. Fix **any**
admissible prime $v$ of the source at that depth. No primitive pair
or assumption on the ordinary rational Selmer group is needed here.

[ReadySource.ray_selmer](../tau-track/TauTrack/Corners/InertTwists/RaySelmer.lean) constructs a number field $F$,
a prime $w$ above $v$ with $F_w\simeq\mathbb Q_v$, and a split
$G_F$-map $d:\mu_p\hookrightarrow W[p]$. Given any finite set $C$
of rational primes, it then constructs primes $r,s$ of $F$ and
$a\in F^\times$. Write $R,S$ for the rational primes below $r,s$.
The three rational primes $v,R,S$ are distinct and $R,S$ avoid $C$.
The conclusion has two parts.

* **Over $F$** the class $y=d_*\delta_F(a)\in H^1(F,W[p])$ satisfies
  the local point condition everywhere except at $w,r,s$. At each
  of those three places it fails that condition. Every other lift of
  $v$ has zero localization. We can also require zero at all lifts of
  $p$, the excluded primes and $C$, with the same exception for $w$.
* **Over $\mathbb Q$** each of $R,S$ has its own nonzero single-site
  relaxed witness, as in [the residual comparison](RESIDUAL-DUALITY.md).
  These witnesses need not be linearly independent. The construction
  of $y$ takes place over $F$ throughout.

## 1. Why two primes work

A single auxiliary prime would have to meet a ray constraint and
detect a Heegner class at once. The useful freedom is to prescribe
the **product** of two ray classes.

Let $\tau$ be the chosen Frobenius lift at $v$, and take $G_F$ to
be the inverse image of $\{1,\bar\rho_p(\tau)\}$ in $G_\mathbb Q$.
The local action factors through this two-element group. Hence the
chosen localization carries $F$ into $\mathbb Q_v$. The proofs
[local_degree_one](../tau-track/TauTrack/Corners/InertTwists/RayLocal.lean), [ray_origin](../tau-track/TauTrack/Corners/InertTwists/RayOrigin.lean) and
[exists_ray_chart](../tau-track/TauTrack/Corners/InertTwists/RayChart.lean) keep this embedding and a Frobenius
$g\in G_F$ whose Artin coordinate is $[w]$ for **every** subsequent
modulus avoiding $w$. Only this particular lift must have local
degree one.

Let $z$ represent the nonzero bottom Heegner class, with conjugation
sign $-1$. If $z(\tau^2)\ne0$, use $\tau$ twice. Otherwise take $u$
in the kernel of the action of $G_K$ on $W[p^{m+1}]$. The existing
[deep detection argument](../tau-track/TauTrack/KolyvaginDeep/ChebotarevDeep.lean)
supplies a choice with nonzero reading. The cocycle identity gives

$$
 z((\tau u)^2)=-z((\tau u^{-1})^2)\ne0.
$$

Here $u$ is viewed in the rational group using the chosen embedding.
On the torsion kernel inversion negates the cocycle value. This is
the step in [opposite_readings](../tau-track/TauTrack/Corners/InertTwists/RayChoice.lean). Both choices still have
the prescribed action on torsion. Lift $u$ to $b\in G_F$ and write
$\alpha_M$ for the [ray class homomorphism](../tau-track/TauTrack/Corners/InertTwists/RayValue.lean). Then

$$
 \alpha_M(gb)\,\alpha_M(gb^{-1})=\alpha_M(g)^2=[w]^2.
$$

Cancellation takes place in an abelian quotient. We never divide a
ray class by two, nor require the ray field to be disjoint from the
field detecting $z$.

[Joint restriction](../tau-track/TauTrack/Corners/InertTwists/RayJoint.lean) uses one finite Galois test over $F$
for the two projections. [Chebotarev over $F$](../tau-track/TauTrack/Corners/InertTwists/RayRealize.lean) provides
degree-one primes outside a finite exclusion set. The
[detection argument](../tau-track/TauTrack/Corners/InertTwists/RayDetect.lean) reads the same Frobenius data over
$\mathbb Q$. Exclude the first rational prime in the second use of
Chebotarev. Thus even when $u=1$, we obtain distinct primes.
See [ray_pair](../tau-track/TauTrack/Corners/InertTwists/RayPair.lean) and [supported_ray](../tau-track/TauTrack/Corners/InertTwists/RaySupport.lean).

## 2. From the ray relation to a class on the curve

The sign convention is $\operatorname{ord}_w(\text{uniformizer})=1$.
The [principal generator](../tau-track/TauTrack/Corners/InertTwists/RayDivisor.lean) satisfies

$$
 [r][s]=[w]^2,\qquad (a)=w^2r^{-1}s^{-1},\qquad a\equiv1\bmod M.
$$

The numerator contributes $2$, which survives modulo every odd $p$.
The denominator gives $-1$ at each auxiliary prime. The element lies in
$F^\times$ and has poles at $r,s$. [SupportedRay.local_kummer](../tau-track/TauTrack/Corners/InertTwists/RayKummer.lean) detects
it already over $F_w$.

The residual action makes the next step elementary. Pick a nonzero
fixed point $P\in W[p]$. The map $X\mapsto e_p(P,X)$ has kernel
$\langle P\rangle$. The negative line of $g$ meets that kernel only
in zero, so the pairing identifies the negative line with $\mu_p$.
Its inverse on that line is the desired injection. Both maps are
equivariant because every element acts on $W[p]$ either trivially
or as $g$. See [RayChart.split](../tau-track/TauTrack/Corners/InertTwists/RaySplit.lean).

[RaySplit.local_maps](../tau-track/TauTrack/Corners/InertTwists/RayTransport.lean) transports the two coefficient
maps to every completion. Each localized class maps to the other.
In particular [RaySplit.unramified](../tau-track/TauTrack/Corners/InertTwists/RayInertia.lean) proves, for $t\nmid p$,

$$
 y_t\text{ is unramified}\quad\Longleftrightarrow\quad
 p\mid\operatorname{ord}_t(a).
$$

At a prime over $p$ this equivalence would be the wrong test.
Instead [deep_ray_modulus](../tau-track/TauTrack/Corners/InertTwists/RayDepth.lean) imposes depth $2e_t+1$ at
each place to be silenced, where $e_t=\operatorname{ord}_t(p)$.
Tau Ceti's local unit filtration gives a $p$-th root there. The
modulus includes all other lifts of $v$ and excludes $w$.

[ReadySource.ray_seed](../tau-track/TauTrack/Corners/InertTwists/RaySeed.lean) now gives exact finite ramification
support $\{w,r,s\}$. At good places away from $p$ the unramified
group is the local Kummer image. [ray_relaxed](../tau-track/TauTrack/Corners/InertTwists/RayGood.lean) also checks
the archimedean places, where the image is killed by both $2$ and $p$.
This proves the asserted relaxed Selmer statement.

## 3. Which part still has to descend

The next target is $x=\operatorname{Cor}_{F/\mathbb Q}y$. At a rational
place $\ell$ the proposed proof needs the local sum over $t\mid\ell$ of
the corestrictions of $y_t$, with the curve and the embeddings identified.
Over $v$ the other local classes vanish, and the chosen
completion has degree one. Elsewhere one needs compatibility with
the local point condition. A global multiplication by $[F:\mathbb Q]$
would lose the single-place information.

Two existing Tau Ceti constructions suggest how to organize that check.
`explicitCor1_mackey` expresses restriction of a corestriction as a
sum over double cosets. The finite Galois theorem
`doubleCosetQuotientEquivPrimesOverOfIsIntegralClosure` identifies a
corresponding double coset space with primes above a fixed prime.
To combine them, pass to a common finite quotient for the action and
the cocycle and compare the chosen localization embeddings. Check the
decomposition group at the target and over the imposed modulus. At
other good places away from $p$, restriction to inertia should suffice
by [the local point criterion](../tau-track/TauTrack/Corners/InertTwists/RayGood.lean).
This last observation may save a separate calculation of local norms.

**The transfer step is open here.** [ReadySource.quadratic_of_ray](../tau-track/TauTrack/Corners/InertTwists/RayReturn.lean)
takes a rational class satisfying the point condition away from
$\{v,R,S\}$ and singular at $v$. The already witnessed auxiliaries
can then be removed. Under exact trace depth $m$ and primitivity of a
two-prime derivative containing the prescribed site, this gives
$\#\mathrm{Ш}(W/K)[p^{m+1}]=p^{2m}$. The trace lattice, primitive
derivative and remaining [primewise hypotheses](QUADRATIC-LOWER.md)
are separate issues.

## 4. Four directions at three

Write $Q(x)=\langle x,x\rangle_v$ for the quadratic reading of a
[local Tate plane](RESIDUAL-DUALITY.md). At $p=3$, scaling a nonzero
vector preserves $Q$. The Kummer line and the values of $Q$ therefore
give a [unique labelling](../tau-track/TauTrack/Corners/InertTwists/TetraVertices.lean).

| Label | Model point | Reading |
|---|---|---|
| 0 | $[1:0]$ | $0$, Kummer |
| 1 | $[0:1]$ | $0$, other null line |
| 2 | $[-1:1]$ | $1$ |
| 3 | $[1:1]$ | $-1$ |

The [tetrahedral action](../tau-track/TauTrack/Corners/InertTwists/TetraDirections.lean) uses the same $(2,3,3)$
triangle group as the [Platonic construction](../tau-track/TauTrack/Corners/Integers/Platonic.lean).
The generators $S,ST$ act by $(01)(23)$ and $(012)$. The rotations
preserving the null edge as a set are precisely $1,S$. In the
actual local space [TateVertices.quarter](../tau-track/TauTrack/Corners/InertTwists/TetraQuarter.lean) supplies
a lift with

$$
 J^2=-I,\qquad Q(Jx)=-Q(x).
$$

The projective motion closes after two steps. A nonzero vector takes
four. When ordinary rational Selmer is zero, the local comparison is
equivalent to this turn carrying the Kummer line onto the relaxed
image. This is a local linear action. There is no asserted global
Galois action by the rotations.

There is also a three-place test. For a rational class with exceptions
only at $v,R,S$, reciprocity gives $Q_v+Q_R+Q_S=0$. Over $\mathbb F_3$
the [three readings](../tau-track/TauTrack/Corners/InertTwists/TetraTransfer.lean) must be all equal or all distinct.
Equal nonzero auxiliary readings, or exactly one zero auxiliary reading,
force $Q_v\ne0$. [SupportedRay.tetra](../tau-track/TauTrack/Corners/InertTwists/RayReturn.lean) then gives a nonzero
rational relaxed class at $v$. This is sufficient and can miss a
singular vector on the second null line. It requires rational input.
