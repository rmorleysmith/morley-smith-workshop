# Higher Kolyvagin derivatives and successive localization kernels

**Question.** Can a pair of length $m$ in the [singleton argument](DERIVATIVE-LOWER.md)
be replaced by several shorter pairs? **Yes, given a chain of derivative
classes with the order and localization properties below.** Lean proves
the count and the splittings, and gives a second criterion for producing
such a chain. The supply of these arithmetic inputs remains open.

As before, take 17a1, 73a1, 89b1 or 113a1 of level $N$ and a prime
$q\equiv3\bmod4$ with $N$ a nonsquare modulo $q$. Write $W=E^{-q}$,
$B=A/2$ for the signed half-amplitude and $m=v_p(|B|)$ at an odd prime $p$.
Use a complete source over one eligible imaginary quadratic field $K$,
unramified at $q$, throughout the argument at $p$. The field may vary with $p$.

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

There are two ways to use the theorem. One can exhibit the finite chain
directly. Alternatively [MaxChain](../tau-track/TauTrack/Corners/InertTwists/MaxChain.lean)
gives a uniform sufficient rule. Call $s$ maximal if $o(\kappa_s)$ is
at least the order exponent of every derivative with at most $|s|$
primes. Start with an undoubled trace in $p^mW(K)$ outside
$p^{m+1}W(K)$, and one primitive derivative point at any finite index $u$.
For each maximal even $s$ of size less than $|u|$ that has yet to reach
full order, `ExtensionRule` asks for two facts.

* Some extension by one prime $\ell$ attains the maximum through size
  $|s|+2$. This asks both for a maximizing extension of **this** $s$
  and for no further increase at the following even size.
* For every fresh prime, the order of each localization on the child's
  support divides the order of the parent class.

[EvenGrowth](../tau-track/TauTrack/Corners/InertTwists/EvenGrowth.lean)
chooses $r$ preserving the orders of the parent and first child together.
The finite–singular inequality forces the new even index to achieve at
least the first child's order. The maximum assumption gives the reverse
inequality. The next even index is therefore maximal, and induction
terminates by comparison with $u$. This also handles flat steps.

Neither a primitive point somewhere in the tower nor monotonicity of
Kolyvagin's order maxima alone supplies the rule. The finite–singular
inequality used here controls the singular quotient from below.
An upper bound on the **full** support localization remains a separate
problem. A concrete next target is the inequality

$$
o(\mathrm{loc}_i\kappa_v)\le o(\kappa_{v\setminus\{i\}})
\quad (i\in v,\ |v|\ \text{odd}).
$$

If established at the relevant children, maximality immediately gives
the second condition. The maximizing extension problem would remain.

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
`TauTrack.Corners.InertTwists.ChainMatching` separately under the
workshop cap. With the previous audit targets built, run
`lake env lean ../scripts/check-derivative-kernels.lean` under the same
cap. The audit checked 2,397 declarations across 141 application modules
and 1,323 across 21 embedding modules. Separate `#print axioms` checks
covered 590 public application theorems. Only `propext`,
`Classical.choice` and `Quot.sound` occurred.
