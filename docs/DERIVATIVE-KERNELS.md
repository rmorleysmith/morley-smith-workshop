# Higher Kolyvagin derivatives and successive localization kernels

[Fixed local laws](FIRST-RECIPROCITY.md) · [Ring class coefficients](RING-CLASS-COEFFICIENTS.md) · [Iterated trace classes](TRACE-STAGES.md) · [Ledger](STRUCTURES.md) §§1.470–1.476

[Conductor pairs](CONDUCTOR-PAIRS.md) · [STRUCTURES](STRUCTURES.md) §§1.114, 1.253, 1.316, 1.349, 1.372, 1.458–1.469

[Two passes](TWO-PASSES.md) · [Cubic origins](CUBIC-ORIGINS.md) · [Secondary descent](SECONDARY-DESCENT.md)

The definite [two-pass proof](TWO-PASSES.md) obtains the residual
square divisor from a relaxed class and local responses, without
assuming a full raised tower. On the auxiliary Heegner side the
[next coefficient](SECONDARY-DESCENT.md) gives a finite test for
a nonzero secondary Selmer class under the deep hypotheses.

**Question.** Can a pair of length $m$ in the [singleton argument](DERIVATIVE-LOWER.md)
be replaced by several shorter pairs? **Yes, given a chain of derivative
classes with the order and localization properties below.** Lean proves
the count and the splittings, and gives a second criterion for producing
such a chain. The supply of these arithmetic inputs remains open.

[The exceptional even derivative](SILENT-DERIVATIVES.md) gives a
separate route. The singleton orders determine the rational primary
exponent. At valuation one a local condition on the supplied support
suffices under a bound on the negative group over the quadratic field.

[What the next derivative measures](NEGATIVE-SELMER.md) identifies
the largest extension gain with a strict Selmer exponent. At trace
valuation one a primitive pair with one prime detecting the bottom
gives a decision from two singleton orders, without assuming the
negative bound.

[The finite walk formula](WALK-SIZE.md) goes further when the
maximizing pairs are supplied. At exact trace depth $m$, the final
order exponent $a_m$ gives primary size $p^{2(a_m-1)}$, including
the case of a shortfall. This argument requires no initial primitive
derivative. [Peak propagation](PEAK-PROPAGATION.md) shows
that one successful prefix forces the same gains on every maximizing
even support at earlier sizes. A lower bound for quadratic Ш forces
adjacent attainment throughout the tower. Under that bound the first
two peaks decide the entire pair condition.

[The quadratic lower bound](QUADRATIC-LOWER.md) gives a converse.
If all earlier maximizing supports admit adjacent extensions, the
peak at any even size at least $2m$ determines the quadratic Ш
count exactly. A second route needs only a primitive pair
at exact trace depth. Both arguments are independent of the
predicted rational count.

[The ray construction](RAY-PAIR.md) starts at any prescribed
admissible prime. The [transfer argument](RAY-TRANSFER.md) proves
that the obstruction survives over $\mathbb Q$. Removing the two
auxiliary exceptions then gives a nonzero relaxed witness. When
ordinary Selmer vanishes, the image fills the second null line
of the [local plane](RESIDUAL-DUALITY.md). At three, the
[tetrahedron](RAY-PAIR.md#4-four-directions-at-three) gives a
second test using only the two auxiliary readings of a rational class.

At depth one, any primitive derivative now suffices over $K$.
At every depth [pair exchange](PAIR-EXCHANGE.md) lets **any**
maximizing singleton reach the global pair peak while avoiding
any finite list of new primes. Consequently $p^{2(P_2-1)}\mid X_m$
for the quadratic layer $X_m$ of [this count](QUADRATIC-LOWER.md#1-the-sharp-count).
The negative residual group over $K$ is a line precisely when
$P_2=P_1$. Neither assertion requires a primitive derivative.

More generally, every even jump is at most $P_2-P_1$. Under the
initial equality the [test for strong BSD and matching](PAIR-EXCHANGE.md#6-the-remaining-odd-steps)
only needs extensions at rising odd sizes, together with the
endpoint and trace inputs.

[Triple exchange](TRIPLE-EXCHANGE.md) proves the next extension for
all maximizing pairs, even when the first two peaks differ. The
first four positive invariant exponents are the first and third
gains, each repeated twice. A full third peak determines both
primary counts. Under the initial equality the first remaining
extension check is from four sites to five when the fifth factor drops.

[The fifth peak and the odd tower](FIFTH-PEAK.md) give the uniform
bound $P_{2j+1}\le P_1+j(P_3-P_1)$. Under the first plateau, every
maximizer extends throughout the first run of equal factors starting
at $c_2$. At a decrease the proof identifies a test inside a smaller
strict kernel.

[The definite tower](DEFINITE-TOWER.md) treats an alternative system
of scalars and classes. At one prime with a normalized layer, the old
odd peak test is equivalent to a definite unit and an auxiliary trace
witness. The comparison passes through the rational primary group.
[Arithmetic layers](ARITHMETIC-LAYERS.md) explains the synthetic
countercheck, the geometric twist map and the normalized Gross period.
[Source hypotheses](DEFINITE-SOURCES.md) separates the cases at three.

[One deformed norm](DEFORMED-NORM.md) gives a point-level test for
these gains. On a support of size $r>0$, each inverse generator
moves coefficient $r+1$ by the same step. Its least return time is
the order of the global derivative class. At a maximizing support
with positive exponent below the ceiling, one full-period extension
determines the entire opposite-sign localization kernel.
[Depth three](DEFORMED-NORM.md#5-the-first-possible-pair-shortfall)
records the constraints that led to the proof of pair exchange.

As before, take 17a1, 73a1, 89b1 or 113a1 of level $N$ and a prime
$q\equiv3\bmod4$ with $N$ a nonsquare modulo $q$. Write $W=E^{-q}$,
$B=A/2$ for the signed half-amplitude and $m=v_p(|B|)$ at an odd prime $p$.
Use a complete source over one eligible imaginary quadratic field $K$,
unramified at $q$, for the derivative chain at $p$. The field may vary
with $p$. Auxiliary residual witnesses may also use a different field.

## 1. The recursion

Use the doubled tower at **fixed depth** $m+1$. For a finite set $s$ of
admissible primes write $\kappa_s$ for its Kolyvagin class and $o(x)$ for
the integer with $\operatorname{ord}(x)=p^{o(x)}$, including $o(0)=0$.
From $\operatorname{Sel}_{p^m}(W/\mathbb Q)$ restrict to $K$, include the
coefficients into $W[p^{m+1}]$ and localize at $i$. Call this map $f_i$.
Let $J_s=\bigcap_{i\in s}\ker f_i$.

At an even index $s$, choose two distinct new primes $\ell,r$. Write
$x=\kappa_{s\cup\{\ell\}}$, $y=\kappa_{s\cup\{r\}}$ and
$t=s\cup\{\ell,r\}$. The two odd classes are fixed by conjugation.
At a step from $k$ to $b\ge k$, require

* $o(\mathrm{loc}_r\kappa_s)=k+1$ and $o(\mathrm{loc}_r x)=b+1$,
* $o(x),o(y)\le b+1$,
* $p^{k+1}$ kills each localization of $x$ on its own index and
  likewise for $y$ on its index. This concerns the full localization.

For $d=b-k>0$, [DerivativePair](../tau-track/TauTrack/Corners/InertTwists/DerivativePair.lean)
proves

$$
p^{2d}|J_t|\ \mid\ |J_s|.
$$

In the sharp case the two classes give an additive isomorphism

$$
(\mathbb Z/p^d)^2\times J_t\ \simeq\ J_s
$$

which restricts to the actual inclusion on $J_t$. A step with $b=k$
uses just the subgroup inclusion. At equality the two kernels then agree.

Start at $(\varnothing,0)$ and continue at $(t,b)$. At the final index
require a derivative point indivisible by $p$ over its own ring class
field and the upper bound $o(\kappa_t)\le b+1$. The
[point test](DERIVATIVE-LOWER.md#1-the-three-tests) forces $b=m$.
These are precisely the finite tests in
[PairChain](../tau-track/TauTrack/Corners/InertTwists/ChainData.lean).
There is no assumption on the Selmer cardinality in a chain.

**Example of the arithmetic of the recursion.** At $m=3$ a chain
$0\to2\to3$ gives a factor $p^4$ followed by $p^2$. Under sharpness the
group is $(\mathbb Z/p^2)^2\times(\mathbb Z/p)^2$, of order $p^6$ and
exponent $p^2$. A single jump $0\to3$ gives the same order with exponent
$p^3$. These are consequences of the indicated patterns. No particular
twist is asserted to realize either pattern.

## 2. Why the old primes disappear

The reciprocity calculation at the first step only had two terms.
At later steps every prime of $s$ could contribute.

1. **Lower the coefficient depth.** Both new classes are killed by
   $p^{b+1}$. [LowerBranches](../tau-track/TauTrack/Corners/InertTwists/LowerBranches.lean)
   lifts them back along the inclusion of those coefficients into the
   ambient level. Local injectivity at admissible places preserves orders
   and reflects the unramified condition. Write $X,Y$ for these classes.
2. **Scale just one argument.** Apply reciprocity to $p^k X,Y$.
   At an old prime the first localization is killed by $p$. The second
   is killed by $p^{k+1}$, hence by $p^b$ since $k<b$.
   [SmallLocal](../tau-track/TauTrack/Corners/InertTwists/SmallLocal.lean)
   proves that the latter class is a multiple of $p$ locally. The key
   count is $|H^1(K_i,W[p^j])|=p^{4j}$ at these primes. Trivial action
   on torsion and coefficient descent bound the kernels of multiplication
   by $p$ and $p^b$, forcing the image of the first to equal the kernel
   of the second. Bilinearity now kills the old pairing terms.
3. **Recover the other localization.** [OldPrimes](../tau-track/TauTrack/Corners/InertTwists/OldPrimes.lean)
   leaves just $\ell,r$. At $r$ the finite–singular inequality and
   $o(\mathrm{loc}_r\kappa_s)=k+1$ force $p^kY$ to have nonzero singular
   image. The unramified $X$ has full local order there. Local duality
   makes the pairing nonzero. Hence the pairing at $\ell$ is nonzero
   as well. There $p^k X$ is killed by $p$, so the unramified $Y$ must
   have full order in its cyclic eigenspace. This proves
   $o(\mathrm{loc}_\ell y)=b+1$ in
   [CrossFull](../tau-track/TauTrack/Corners/InertTwists/CrossFull.lean).
4. **Return to the rational group.** Descend $p^{k+1}x,p^{k+1}y$ at
   the original ambient depth. Their lifts $a,c$ to the rational Selmer
   group are killed by $p^d$ and lie in $J_s$. We have $f_\ell(a)=0$,
   while $f_\ell(c)$ and $f_r(a)$ both have order $p^d$.
   [KernelCount](../tau-track/TauTrack/Corners/InertTwists/KernelCount.lean)
   counts the two images in succession.
   [KernelSplit](../tau-track/TauTrack/Corners/InertTwists/KernelSplit.lean)
   uses these tests to prove injectivity of
   $(u,v,z)\mapsto ua+vc+z$ for $z\in J_t$. Equality of orders gives
   surjectivity. The coordinates depend on the choices.

## 3. What is still required

The [two Selmer tests](PEAK-PROPAGATION.md#5-returning-to-the-four-families)
are each equivalent to the derivative chain under the local family
hypotheses. Proving one of them uniformly remains open.
The [primitive point criterion](QUADRATIC-LOWER.md#1-the-sharp-count)
reduces the quadratic size test at exact trace depth to adjacent
attainment before any given primitive point. A primitive pair
supplies this attainment automatically. For passage to the
rational group the negative residual line still matters.

One can also exhibit the finite chain
directly. Alternatively [MaxChain](../tau-track/TauTrack/Corners/InertTwists/MaxChain.lean)
gives a uniform sufficient rule. Call $s$ maximal if $o(\kappa_s)$ is
at least the order exponent of every derivative with at most $|s|$
primes. Start with an undoubled trace in $p^mW(K)$ outside
$p^{m+1}W(K)$, and one primitive derivative point at any finite index $u$.
For each maximal even $s$ of size less than $|u|$ that has yet to reach
full order, [ReadySource.chain_of_max_extension](../tau-track/TauTrack/Corners/InertTwists/ExactSource.lean)
asks for a single global comparison. Some extension by one prime $\ell$
must attain the maximum through size $|s|+2$. This requires a maximizing
extension of **this** $s$ and no further increase at the following
even size. The full support bounds in `ExtensionRule` now follow by
[extension_iff](../tau-track/TauTrack/Corners/InertTwists/EdgeOrder.lean).

[EvenGrowth](../tau-track/TauTrack/Corners/InertTwists/EvenGrowth.lean)
chooses $r$ preserving the orders of the parent and first child together.
The finite–singular inequality forces the new even index to achieve at
least the first child's order. The maximum assumption gives the reverse
inequality. The next even index is therefore maximal, and induction
terminates by comparison with $u$. This also handles flat steps.

[Global exchange](GLOBAL-EXCHANGE.md) now compares unrelated supports.
It gives equivalent local and Selmer tests for reaching the next even
maximum and a propagation rule along directed swaps. The general
existence of the required witnesses is open. On a sharp maximizing
walk both one-prime kernels have size equal to the geometric mean of
the adjacent even kernel sizes.

### The local order identity

Let $i\in v$, $u=v\setminus\{i\}$, $n=p^{m+1}$ and $U_i$ be the
unramified subgroup. For the ring class system with its usual good
reduction, residual image and odd prime hypotheses,
[edge_order](../tau-track/TauTrack/Corners/InertTwists/EdgeOrder.lean)
proves

$$
o(\mathrm{loc}_i\kappa_u)=
o(\mathrm{loc}_i\kappa_v\bmod U_i)=o(\mathrm{loc}_i\kappa_v).
$$

This holds for **both parities** and includes vanishing. In particular,
if a power of $p$ makes the child's localization unramified, the same
power kills it. This statement concerns the cyclic subgroup generated
by this class. It does not identify the whole local cohomology with its
singular quotient.

The known finite–singular inequality gives the first inequality from
left to right. Passing to a quotient gives the second. To close the
loop, take any natural number $d$ killing the left-hand class.

1. The parent splits locally. Its point $P$ is rational over the local
   field and the Kummer criterion gives $dP=nZ$. Write $M=\ell+1$ for
   the length of the new orbit, $a$ for the Frobenius trace, and $Y'$
   for the derivative with the new operator omitted. Both $M$ and $a$
   are divisible by $n$. For an inertia lift $g$ of the chosen generator
   the descent correction is $Q(g)=(M/n)Y'-(a/n)P$.
2. The Heegner congruence gives $\overline{Y'}=F\bar P$. Thus
   $d\overline{Q(g)}=M F\bar Z-a\bar Z=0$. This is the characteristic
   polynomial $F^2-aF+\ell=0$ applied to $F\bar Z$ with $F^2=1$
   on the quadratic residue extension. See
   [FrobMoment](../tau-track/TauTrack/Corners/InertTwists/FrobMoment.lean)
   and [LocalAnnihilator](../tau-track/TauTrack/Corners/InertTwists/LocalAnnihilator.lean).
3. The subtlety is the division point in the descent cocycle. Choose
   $nV=Y'$ and take $R=\sum_{j=0}^{M-1}j g^j V$, a division point
   of the full derivative. Inertia disappears upon reduction. For
   **every** local Galois element $h$, the conjugates $hg^jh^{-1}$
   are still inertia. Hence
   $\overline{hR}=c\,\overline{hV}$ with $c=M(M-1)/2$.
   Since $n$ is odd and divides $M$, $n\mid c$. The expression becomes
   $(c/n)\overline{hY'}$. The local image on the child level is generated
   by $g$ because the parent splits and the relative group is cyclic
   with this generator. Thus $\overline{hY'}=\overline{Y'}$.
   See [InertiaMoment](../tau-track/TauTrack/Corners/InertTwists/InertiaMoment.lean)
   and [RingAnnihilator](../tau-track/TauTrack/Corners/InertTwists/RingAnnihilator.lean).
4. The cocycle law extends the reduction of $dQ(g)$ to all powers and
   then to all $h$ by that same cyclicity. Consequently
   $d(hR-R-Q(h))$ reduces to zero. It is $n$-torsion, and the reduction
   kernel has no such torsion away from $p$. This proves the reverse
   bound on the **full** class. See
   [ReductionKernel](../tau-track/TauTrack/Corners/InertTwists/ReductionKernel.lean)
   and [MomentDescent](../tau-track/TauTrack/Corners/InertTwists/MomentDescent.lean).

### One increase and its repetitions

Assume the local descent hypotheses for the rational Selmer calculation.
At a maximal even $s$ of positive order exponent $k+1$, take **any**
child with order exponent $k+1+d$, $d>0$. Then

$$
p^{2d}\mid |J_s|.
$$

Indeed, the [largest one-prime increase](../tau-track/TauTrack/Corners/InertTwists/JumpLower.lean)
exists since the possible orders form a finite set. Choose a child at
that maximum, then a second prime detecting both it and the parent.
Deleting any prime of either child leaves an index of size $|s|$.
The local identity and maximality of $s$ supply both support bounds in
section 1. The pair calculation gives at least the claimed divisor.
No global extension rule enters this single step.

For the four families, at exact trace depth $m$,
[ReadySource.partial_lower](../tau-track/TauTrack/Corners/InertTwists/ExactSource.lean)
therefore gives $p^{2\max(0,o(\kappa_{\{i\}})-1)}\mid
|\operatorname{Sel}_{p^m}(W/\mathbb Q)|$ for every admissible $i$.
A singleton of order $p^3$ already gives $p^4$, even at greater depth.

There is a [repetition theorem](../tau-track/TauTrack/Corners/InertTwists/RepeatJump.lean).
Fix a largest child at $\ell$ with a strict increase. Chebotarev can
choose $r$ outside any finite set. Reciprocity gives the same full
order for each child localized at the other's prime. The local identity
then gives this order at **both** primes of the common two-prime
extension. Its global order can be larger. At the top possible order
this ambiguity disappears. In particular at exact positive bottom
depth one primitive singleton gives
[primitive points](../tau-track/TauTrack/Corners/InertTwists/RepeatPrimitive.lean)
at $\{r\}$ and $\{\ell,r\}$ outside any finite list of choices for $r$.
The existence of an initial primitive singleton is a strong condition,
as the [exponent obstruction](DERIVATIVE-LOWER.md#4-why-higher-indices-matter) illustrates.

For the symmetry comparison with all-genera Noether charges and the
separate A₂ and Gross leads, see [Which moments survive?](MOMENTS-AND-PROJECTIONS.md).

## 4. Closing the count

[PairChain.terminal](../tau-track/TauTrack/Corners/InertTwists/PairChain.lean)
retains the last kernel in the lower divisibility. The exponents
telescope, so from the empty index the divisor is $p^{2m}|J_t|$.
[ChainTrace](../tau-track/TauTrack/Corners/InertTwists/ChainTrace.lean)
shows the bottom class is nonzero. Thus the trace witness needed for
the earlier upper bound follows from the same chain.
[ChainInput.exact_primary](../tau-track/TauTrack/Corners/InertTwists/ChainInput.lean)
gives

$$
|\operatorname{Sel}_{p^m}(W/\mathbb Q)|
=|\mathrm{Ш}(W/\mathbb Q)[p^\infty]|=p^{2m}.
$$

Two consequences use the full strength of this squeeze.

* [ReadySource.detect_terminal](../tau-track/TauTrack/Corners/InertTwists/TerminalSupport.lean)
  gives an even index with a primitive derivative point whose primes
  jointly detect every rational Selmer class. Its kernel has order one.
* [ReadySource.split_path](../tau-track/TauTrack/Corners/InertTwists/SplitPath.lean)
  forces equality at every step. Each positive jump splits off a pair
  and the next kernel has order $p^{2(m-b)}$. The sum of the jump
  lengths is $m$. This gives a recursive decomposition with the actual
  kernels as complements. It makes no canonical choice of basis.

[ChainMatching](../tau-track/TauTrack/Corners/InertTwists/ChainMatching.lean)
allows the chain or the earlier singleton criterion independently at
each prime of $B$. `DerivativeInputs.lower` then gives
$B^2\mid |\operatorname{Sel}_{|B|}|$. Choose any nonzero trace
coordinate $z$ from [nonvanishing](NONVANISHING-TWISTS.md). For odd
primes of $z$ outside $B$ still supply ordinary trace witnesses at
depth one. `TraceResult.strong_of_derivatives` then gives $2B$ in the
trace lattice, strong BSD and matching for every supplied
Siegel–metaplectic datum. The hypotheses are open in general.

## Verification and sources

The proof builds on Kolyvagin's derivative method and the order
invariants in [KolyvaginDeep/Structure](../tau-track/TauTrack/KolyvaginDeep/Structure.lean).
It reuses the workshop's simultaneous Chebotarev theorem,
[KolyvaginDeep/Main](../tau-track/TauTrack/KolyvaginDeep/Main.lean),
the local Euler characteristic calculation in
[Kolyvagin/HeegnerLocal](../tau-track/TauTrack/Kolyvagin/HeegnerLocal.lean),
Tau Ceti and Mathlib. The local coefficient argument adapts
[FiniteSingularDeep](../tau-track/TauTrack/KolyvaginDeep/FiniteSingularDeep.lean)
to the trivial local action on torsion. The recursion and sufficient
conditions here are proved directly in this branch.

From `tau-track/` build `TauTrack.Corners.InertTwists.SplitPath` and
`TauTrack.Corners.InertTwists.ChainMatching`, then
`TauTrack.Corners.InertTwists.RepeatPrimitive`,
`TauTrack.Corners.InertTwists.MeanIteration`,
`TauTrack.Corners.InertTwists.SilentSource`,
`TauTrack.Corners.InertTwists.AuxiliaryShear`,
`TauTrack.Corners.InertTwists.StrictInformation`,
`TauTrack.Corners.InertTwists.PairingCharge`,
`TauTrack.Corners.InertTwists.EtaZetaMoment`,
`TauTrack.Corners.InertTwists.ThetaWave`,
`TauTrack.Corners.InertTwists.QuadraticCases`,
`TauTrack.Corners.InertTwists.PrimitiveHorizon`,
`TauTrack.Corners.InertTwists.GlobalAxis`,
`TauTrack.Corners.InertTwists.OrthogonalBalance`,
`TauTrack.Corners.InertTwists.PrescribedSites`,
`TauTrack.Corners.InertTwists.RaySelmer`,
`TauTrack.Corners.InertTwists.RayReturn`,
`TauTrack.Corners.InertTwists.TetraQuarter`,
`TauTrack.Corners.InertTwists.DepthOneRise`,
`TauTrack.Corners.InertTwists.PairJump`,
`TauTrack.Corners.InertTwists.ArithmeticOrder`,
`TauTrack.Corners.InertTwists.NormFactorial`,
`TauTrack.Corners.InertTwists.DepthThreeKernel`,
`TauTrack.Corners.InertTwists.OddMatching`,
`TauTrack.Corners.InertTwists.FourFactors`,
`TauTrack.Corners.InertTwists.OddFactorTest`,
`TauTrack.Corners.InertTwists.SexticTest`,
`TauTrack.Corners.InertTwists.BipartiteLocal`,
`TauTrack.Corners.InertTwists.BipartiteScaling`,
`TauTrack.Corners.InertTwists.BipartiteComparison`,
`TauTrack.Corners.InertTwists.BipartiteExistence`,
`TauTrack.Corners.InertTwists.BipartiteRank`,
`TauTrack.Corners.InertTwists.GeometricSelmer`,
`TauTrack.Corners.InertTwists.GrossIntegralExamples`,
`TauTrack.Corners.InertTwists.GrossIntegralFinite`,
`TauTrack.Corners.InertTwists.GrossSimplex`,
`TauTrack.Corners.InertTwists.DefiniteTraces`,
`TauTrack.Corners.InertTwists.DefiniteInertia`,
`TauTrack.Corners.InertTwists.DefiniteCharacters`,
`TauTrack.Corners.InertTwists.DefinitePair`,
`TauTrack.Corners.InertTwists.DerivedThree`,
`TauTrack.Corners.InertTwists.DerivedLower`,
`TauTrack.Corners.InertTwists.RaisedUniqueFree`,
`TauTrack.Corners.InertTwists.DefiniteWitness` and
`TauTrack.Corners.InertTwists.DefiniteWitnessGenus` separately under the
workshop cap. The earlier coefficient targets are
`DerivedSquarefree`, `DerivedCube`, `DerivedCubic`, `NormSelmer`,
`NormMixedPoint` and `RationalWeight` in the same namespace. Also build `DefiniteForget`,
`DefiniteFirstLaw`, `DerivedContentDepth`, `DerivedPicAction`,
`NormChoices`, `NormUnitTower`, `NormUnitDetector` and `NormUnitFresh`.
With the previous audit targets built, run
`lake env lean ../scripts/check-derivative-kernels.lean` under the same
cap. The audit checked 10,216 declarations including 5,569 theorems
across 494 application modules
and 1,323 across 21 embedding modules. Separate `#print axioms` checks
covered 1,806 public application theorems. Only `propext`,
`Classical.choice` and `Quot.sound` occurred.
