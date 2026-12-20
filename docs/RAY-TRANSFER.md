# How one prime survives corestriction

Choose an admissible prime $v$ **before** choosing any auxiliary
primes. The [ray construction](RAY-PAIR.md) finds a class over a
larger field $F$ with three exceptional places $w,r,s$. They lie over
distinct rational primes $v,R,S$. How much of the class survives the
sum over embeddings back to $\mathbb Q$?

The local obstruction at $w$ occurs **once** at $v$. The other terms
together contribute a coboundary in the group of points. This proves
the required comparison even if $p$ divides $[F:\mathbb Q]$.

For the [four families](DERIVATIVE-KERNELS.md), this gives a nonzero
rational class with the point condition everywhere away from $v$.
It removes the visibility hypothesis from the
[quadratic lower bound](QUADRATIC-LOWER.md). At exact depth one a
primitive derivative of **any** support size now suffices. At greater
depths a missing square can force an exact repetition of a jump, as
in [§4](#4-when-the-first-jump-must-repeat).

## 1. One fixed term

Let $F/k$ be an extension of number fields and $W/k$ an elliptic
curve. Fix $F\hookrightarrow k^{\rm sep}$. At a finite place $v$,
call a class **locally soluble** if its localization comes from a
local point. By the Kummer sequence this says its image in
$H^1(k_v,W)$ is zero. A class outside this kernel is **singular**.

For $y\in H^1(F,W[p])$ put $x=\operatorname{Cor}_{F/k}y$.
[curveCor_local](../tau-track/TauTrack/Corners/InertTwists/TransferLocal.lean)
says that if $y$ is locally soluble at all $u\mid v$, so is $x$ at
$v$. Now take one $w\mid v$ with $F_w\simeq k_v$ and the compatible
local embedding. Assume local solubility at every other lift. Then
[curveCor_single](../tau-track/TauTrack/Corners/InertTwists/TransferLocal.lean) gives

$$
\operatorname{loc}_v x\in U_v
\quad\Longleftrightarrow\quad
\operatorname{loc}_w y\in U_w ,
$$

where $U$ denotes the local Kummer image. We may allow ramification
and nonzero Kummer classes at the other lifts. The theorem compares
membership in $U$, without choosing coordinates on a singular line.

### Why the sum cancels

Write $G=G_k$, $D=G_F$ in the subgroup model and $I=G/D$ for the
finite set of embeddings. The local group $H=G_{k_v}$ acts on $I$
through $\phi:H\to G$. For each coset $i$ choose a representative
$t_i$, with $t_D=1$. With $c$ a cocycle on $D$ and $u$ the map to
points over $k_v^{\rm sep}$, the summand at target $i$ is

$$
A(g,i)=u\left(t_i\,c\left(t_i^{-1}\phi(g)t_{g^{-1}i}\right)\right).
$$

[curveCor](../tau-track/TauTrack/Corners/InertTwists/TransferClass.lean)
uses Tau Ceti's explicit corestriction on continuous cohomology.
[cor_boundary](../tau-track/TauTrack/Corners/InertTwists/TransferClass.lean) and [transfer_law](../tau-track/TauTrack/Corners/InertTwists/TransferTrace.lean)
connect that map to the identity

$$
A(gh,i)=A(g,i)+gA(h,g^{-1}i).
$$

Suppose the stabilizer of each $i$ has an origin, a point $a_i$
such that $A(g,i)=g a_i-a_i$ whenever $gi=i$. Choose one origin per
orbit and transport it to obtain $b_i$ throughout the orbit.
The stabilizer equation makes this independent of the choice of
transport. Now [orbit_origins](../tau-track/TauTrack/Corners/InertTwists/TransferOrbit.lean) gives

$$
A(g,i)=g b_{g^{-1}i}-b_i,\qquad
\sum_i A(g,i)=g\left(\sum_i b_i\right)-\sum_i b_i.
$$

The second equality just reindexes the first sum. If one fixed
index is exceptional, its complement is still a union of orbits.
Apply the argument there. The fixed summand is left with coefficient
one. See [orbit_sum_single](../tau-track/TauTrack/Corners/InertTwists/TransferOrbit.lean) and
[transfer_single](../tau-track/TauTrack/Corners/InertTwists/TransferTrace.lean).

### Which points and which stabilizers?

The point killing a local cocycle can have order greater than $p$.
[point_boundary](../tau-track/TauTrack/Corners/InertTwists/TransferPoints.lean) therefore works with the full group
of points. [point_square](../tau-track/TauTrack/Corners/InertTwists/TransferPoints.lean) transports points across
the square of separable closures. The completion comparison uses
$k_v\otimes_k F\simeq\prod_{u\mid v}F_u$ to establish uniqueness on a
chosen factor. This identifies the stabilizer condition with precisely
the local point condition, by [local_stabilizer](../tau-track/TauTrack/Corners/InertTwists/TransferSquare.lean)
and [origin_iff_point](../tau-track/TauTrack/Corners/InertTwists/TransferPlace.lean).

For the compatible degree-one lift the identity coset is fixed.
[lift_other](../tau-track/TauTrack/Corners/InertTwists/TransferLift.lean) shows that every other coset belongs to
a different lift from $w$. This is where local degree one matters.
At infinite places the image is killed by $2$ and by $p$, so it
vanishes for odd $p$. [curveCor_away](../tau-track/TauTrack/Corners/InertTwists/TransferGlobal.lean) assembles
the local implications for any set of allowed finite exceptions.

## 2. From three exceptional places to one

Return to $k=\mathbb Q$. Assume a complete ready source over the
eligible imaginary quadratic field $K$, the local family hypotheses,
$q$ unramified in $K$, odd $p$, and a base point outside
$p^{m+1}W(K)$. These are the assumptions of
[ReadySource.ray_selmer](../tau-track/TauTrack/Corners/InertTwists/RaySelmer.lean). The auxiliary field $F$ in
§1 has a different role from $K$.

1. [SupportedRay.descend](../tau-track/TauTrack/Corners/InertTwists/RayTransfer.lean) gives a rational class
   soluble away from $\{v,R,S\}$ and singular at $v$. No assertion
   about singularity at $R$ or $S$ is needed.
2. The construction already supplied separate rational witnesses
   for $R$ and $S$. [SupportedSites.repair](../tau-track/TauTrack/Corners/InertTwists/SupportedSites.lean) and
   [SupportedRay.prescribed](../tau-track/TauTrack/Corners/InertTwists/RayTransfer.lean) give a nonzero class in
   $R(\{v\})$, using the [relaxed groups](RESIDUAL-DUALITY.md).
3. If ordinary rational Selmer is nonzero it can supply that class.
   If it vanishes, the class must be singular at $v$. In this case
   the image at $v$ is its own orthogonal complement. For any set
   $A$ of $n$ distinct admissible rational sites, $\#R(A)=p^n$.

Step 2 is an existence argument. It need not preserve the original
class. See [ReadySource.every_site](../tau-track/TauTrack/Corners/InertTwists/EverySite.lean),
[ReadySource.site_comparison](../tau-track/TauTrack/Corners/InertTwists/EverySite.lean),
[ReadySource.supported_admissible](../tau-track/TauTrack/Corners/InertTwists/EverySite.lean) and
[SupportedSites.total](../tau-track/TauTrack/Corners/InertTwists/SupportedSites.lean). This proves the particular
residual comparison needed here without invoking general Poitou–Tate
duality.

## 3. From any rise to a pair

Assume now **exact** trace depth $m$. Thus the base point is also
in $p^m W(K)$. Use the [doubled system](QUADRATIC-LOWER.md) over
$K$ at modulus $p^{m+1}$. Set

$$
a(t)=\log_p\operatorname{ord}(\kappa_t),\qquad
P_j=\max_{|t|\le j} a(t),\qquad
X_m=\#\text{Ш}(W/K)[p^{m+1}].
$$

Here $P_0=1$ and $P_j\le m+1$. A derivative point is primitive
when it is not divisible by $p$ in its point group. By
[full_at](../tau-track/TauTrack/Corners/InertTwists/ChainData.lean) this is equivalent to $a(t)=m+1$.

Take **any** nonempty support and choose one of its primes.
The witness from §2 gives [visibility](../tau-track/TauTrack/Corners/InertTwists/EverySite.lean) by restriction
and change of coefficients. In a putative failure of the first
square, an inclusion-minimal rise would have the very pattern of
residual children excluded by [ReadySource.no_residual_children](../tau-track/TauTrack/Corners/InertTwists/EverySite.lean).
Consequently [ReadySource.first_square](../tau-track/TauTrack/Corners/InertTwists/EveryRise.lean) and
[ReadySource.rise_repeats](../tau-track/TauTrack/Corners/InertTwists/EveryRise.lean) give

$$
a(u)>1\quad\Longrightarrow\quad p^2\mid X_m
\quad\Longrightarrow\quad
\forall i\text{ with }a(\{i\})=P_1,\ \exists r\ne i,\ a(\{i,r\})>1 .
$$

The prime $r$ can avoid any prescribed finite set, even $u$. The
second arrow uses [ReadySource.quadratic_iff_pair](../tau-track/TauTrack/Corners/InertTwists/QuadraticGap.lean).
This controls the threshold one. Equality with $a(u)$ would require
more information.

* At $m=1$ there is only one possible exponent above one. Thus
  $X_1=p^2$ **if and only if** some derivative point is primitive.
  It can then be replaced by a primitive pair through any maximizing
  singleton. See [ReadySource.quadratic_iff_primitive](../tau-track/TauTrack/Corners/InertTwists/DepthOneRise.lean)
  and [ReadySource.primitive_repeats](../tau-track/TauTrack/Corners/InertTwists/DepthOneRise.lean).
* At **every** depth, one primitive pair implies $X_m=p^{2m}$ and
  every maximizing support has a fresh maximizing child outside
  any finite list. Neither prime of the pair has to maximize by
  itself. See [ReadySource.quadratic_of_primitive_pair](../tau-track/TauTrack/Corners/InertTwists/EveryRise.lean)
  and [ReadySource.adjacent_of_primitive_pair](../tau-track/TauTrack/Corners/InertTwists/EveryRise.lean).
  The [negative residual test](NEGATIVE-SELMER.md) then supplies
  the extra input to [ReadySource.chain_of_primitive_pair](../tau-track/TauTrack/Corners/InertTwists/EveryRise.lean).

## 4. When the first jump must repeat

Take an even support $w$ of size $n$ with $a(w)=P_n=b+1$. Write
$P_1=d+1$. Assume that no support of size less than $n$ has beaten
$P_1$. This is automatic for $n=2$. Then
[ReadySource.early_repeat](../tau-track/TauTrack/Corners/InertTwists/EarlyRepeat.lean) says

$$
p^{2b}\nmid X_m
\quad\Longrightarrow\quad
0<d<b,\qquad P_{n+1}-P_n=d=P_1-P_0 .
$$

Moreover $w$ itself admits an extension attaining this next peak
outside every finite exclusion set.

**Why equality?** The [odd_le_first](../tau-track/TauTrack/Corners/InertTwists/JumpProfile.lean) already gives
the upper bound $d$. For the reverse direction suppose the divisor
fails. [early_shadow](../tau-track/TauTrack/Corners/InertTwists/EarlyShadow.lean) shows that every prime $r$
detecting the bottom class is outside $w$ and sees $\kappa_w$ at
full order. Replacing any one prime of $w$ by $r$ reduces the
exponent to at most $b$. The [edge_order](../tau-track/TauTrack/Corners/InertTwists/EdgeOrder.lean) therefore
makes $y=p^b\kappa_{w+r}$ vanish at the old primes. It is singular
at $r$ and satisfies the point condition everywhere else.

If $d=0$, the odd jump bound kills each such $y$ by $p$. That gives
the forbidden residual children of §3. If $d>0$, take a maximizing
singleton $i$. The fixed Selmer class $x=p\kappa_{\{i\}}$ has order
$p^d$. Choose $r$ detecting both $x$ and the bottom class, using
[strict_detect](../tau-track/TauTrack/Corners/InertTwists/StrictRise.lean). If $y$ had order at most $p^d$, the
pairing at depth $d$ would have a single nonzero contribution, at
$r$. [rise_local](../tau-track/TauTrack/Corners/InertTwists/RiseTerm.lean) rules this out by reciprocity. Hence
$a(w+r)\ge b+1+d$, attaining the upper bound. See [early_jump](../tau-track/TauTrack/Corners/InertTwists/EarlyJump.lean).

### The first possible exception

**Update.** [Replacing a prime](PAIR-EXCHANGE.md) now rules out
the pair shortfall in this section at every exact depth. The argument
below records how restrictive a failure would already have to be.

For pairs, [ReadySource.pair_jump](../tau-track/TauTrack/Corners/InertTwists/PairJump.lean) forces

$$
p^{2(P_2-1)}\nmid X_m
\quad\Longrightarrow\quad
1<P_1<P_2,\qquad P_3=P_2+P_1-1\le m+1 .
$$

So $p^{2(P_2-1)}\mid X_m$ at all depths $m\le2$.
At $m=3$ the only possible shortfall profile through size three is
$(P_0,P_1,P_2,P_3)=(1,2,3,4)$. This is a necessary pattern.
In that case every maximizing pair avoids every maximizing
singleton. Each such pair has [a fixed strict kernel of dimension two](DEFORMED-NORM.md#5-the-first-possible-pair-shortfall)
over $\mathbb F_p$ and extends to a triple of full period outside
any finite list. The [descent](PAIR-EXCHANGE.md#4-removing-readings-in-a-finite-group) excludes this separation.

At any depth a
strictly smaller third jump also gives the divisor, by
[ReadySource.pair_divisor](../tau-track/TauTrack/Corners/InertTwists/PairJump.lean).

**What remains.** The pair divisor equals the target $p^{2m}$ when
$P_2=m+1$. The argument does not produce a primitive pair uniformly.
The [trace lattice and exact witnesses](DERIVATIVE-KERNELS.md#3-what-is-still-required)
and the passage from the quadratic count to the rational one
remain separate arithmetic questions.
