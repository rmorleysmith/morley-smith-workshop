# Central values and a BSD criterion for four families of quadratic twists

**Proposed Palomar entry.** [Challenge.lean](Challenge.lean) states the twelve comparison targets in
Mathlib vocabulary. [Solution.lean](Solution.lean) proves each from its namesake
in [Headline](../External/Headline.lean). The [bridges](bridges.md) identify the
two vocabularies for arbitrary elliptic curves over ℚ before specializing to the
four families. The [local verification record](checks.md) gives the checks made
before the port to the module system and the clean comparator run made after it.

**Lake Comparator passed on all twelve targets.** On 21 December 2026 the
[clean run](checks.md#clean-comparison) built the modules and replayed the
Solution export in Lean’s kernel. The earlier [declaration check](checks.md#declaration-comparison)
matched all twelve target types and all 169 shared declarations after the
four Galois action helpers became public.

Relative links leaving this directory, including all links to `../External/`,
resolve within the repository. The entry has not been submitted.

## The families

Fix one row. The five coefficients are in the order
$(a_1,a_2,a_3,a_4,a_6)$ of a generalized Weierstrass equation.

| Base curve | Conductor N | Coefficients | Number of ternary forms | Unconditional theorem |
|---|---:|---|---:|---|
| 17a1 | 17 | (1, −1, 1, −1, −14) | 2 | `unconditional17` |
| 73a1 | 73 | (1, −1, 0, 4, −3) | 6 | `unconditional73` |
| 89b1 | 89 | (1, 1, 0, 4, 5) | 8 | `unconditional89` |
| 113a1 | 113 | (1, −2, 0, 4, −7) | 10 | `unconditional113` |

Take **any prime** $q\equiv3\pmod4$ with N a nonsquare modulo q.
In particular $q\ne N$. The curve W is the twist of the indicated base E by
$-q$. All integral presentations $t^2-4n=-q$ are allowed. One can always take
$t=1$ and $n=(q+1)/4$. The family statements have no upper bound on q.

For the ordered matrices and signs in [Challenge.lean](Challenge.lean), set

$$
e_i=\#\{x\in\mathbb Z^3:x^\mathsf{T}S_i x=q\},\qquad
A=\sum_i\psi_i e_i,\qquad B=|A/2|.
$$

Count every vector, including both signs. The matrix in this formula is the
one printed in the file, with no extra factor of two. The workshop proves
$A\equiv2\pmod4$, so the integer division in Lean is exact. The field
`Unconditional.odd` states that B is odd. Positivity follows because B is a
natural number and zero is even.

## What is proved without literature hypotheses

Each theorem in the table gives all eight fields of `Unconditional W B`.

* W has exactly two rational points and Mordell–Weil rank zero. Weak BSD holds.
* The Hasse–Weil series admits an entire continuation. For every such F,
  $\operatorname{Re} F(1)/\Omega_W=B^2$, with the full real period of a minimal
  equation. This is the precise real-valued clause of the theorem.
* B is odd, and the Tate–Shafarevich group Ш(W) is finite of odd order.
* **Strong BSD for W is equivalent to $\#\text{Ш}(W)=B^2$.**

Here Ш consists of the continuous degree-one Galois cohomology classes trivial
at every completion, including the real place. Weak BSD requires a meromorphic
continuation agreeing with the series for Re(s) > 3/2 whose order at one is the
rank. Strong BSD requires the same continuation to have the predicted leading
coefficient and requires finite Ш. The Challenge explicitly includes finite
generation modulo torsion to form the regulator. Mordell–Weil supplies that
witness. At rank zero the regulator is one. Over ℚ the field discriminant
factor is one. For every member, the fields `ArithmeticFactors.tamagawa`
and `ArithmeticFactors.torsion` in [FamilyFactors](../Corners/InertTwists/FamilyFactors.lean)
give Tamagawa product four and torsion order two. The structure
[`FamilyData`](../Corners/InertTwists/OddBSD.lean) extends `ArithmeticFactors`.
Thus the finite local factor cancels the squared torsion denominator. This explains
why the remaining equality involves just the integer square.

## What the four additional hypotheses give

Each row assumes `Cited`, whose four fields are specified below. All the conditions
on the family remain in force.

| Theorem | Additional restriction |
|---|---|
| `cited17_of_ordinary` | q ≥ 5 and 17a1 ordinary at q |
| `cited17` | q ≡ 7 mod 8, which supplies both preceding conditions |
| `cited73`, `cited89`, `cited113` | q ≥ 5 |

The conclusion `UnderCited N W B` gives $\#\text{Ш}(W)\mid B^2$ and
$B^2=\#\text{Ш}(W)N^\delta$ for some natural number $\delta$. Thus every
valuation away from N is determined. Strong BSD holds exactly when
$v_N(\#\text{Ш}(W))=2v_N(B)$. When $N\nmid B$, the quotient has to be
one, proving the exact order and strong BSD **under those inputs**.

**Open case.** If N divides B, the argument does not determine the exponent
at N. At N the twist has nonsplit multiplicative reduction. Its other bad prime q
is additive. The ordinary and supersingular equalities below are for good
reduction and the additive equality handles q. No equality at N follows from
the upper bound alone. The conditional family theorems also make no assertion
at q = 3 or at a nonordinary q for 17a1 outside their domains.

### Three explicit twists

The numbers in the fourth column are **conditional conclusions**. The hypotheses
are arguments of the theorems. Each conclusion includes strong BSD.

| Theorem | W and (t,n) | Signed A, B | Order of Ш | Inputs |
|---|---|---|---:|---|
| `member17_7` | 17a1 by −7, (1,2) | −2, 1 | 1 | Kato, additive |
| `member89_23` | 89b1 by −23, (1,6) | −6, 3 | 9 | Kato, additive, ordinary |
| `member17_139` | 17a1 by −139, (1,35) | −6, 3 | 9 | Kato, additive, supersingular |

For the last two, the only prime dividing B is 3. At 3 the base 89b1 has trace 2
and 17a1 has trace 0. This accounts for the different third inputs. For the first,
B is a unit, so even that step disappears. The amplitude proofs are in
[ExampleAmplitudes](../External/ExampleAmplitudes.lean) and
[At139.amplitude](../Corners/InertTwists/Class139.lean). See also
[Examples](../External/Examples.lean) for the applications with reduced inputs.

## Precisely what is assumed

The [four propositions](../External/Sources.lean) quantify over arbitrary eligible
elliptic curves over ℚ. They are explicit hypotheses and have no proofs in this
entry. The unconditional statements use none of them. Write $r_V$ for a
**nonzero rational** central ratio in the sense above,
$T_V=\#V(\mathbb Q)_{\rm tors}$, and
$c_V=\prod_v c_v(V)$ over finite places. Surjectivity means that every additive
automorphism of V[p] comes from the absolute Galois group of ℚ. Each equality
input takes finiteness of the entire Ш of the curve being evaluated, allowing
the p-primary order to be read by valuation.

1. **`KatoBound`**, published. For E with such a ratio, Ш(E) is finite. For
   every odd prime p of nonadditive reduction with surjective action on E[p],
   $v_p(\#\text{Ш}(E)c_E)\le v_p(r_E)+2v_p(T_E)$.
   [Stein–Wuthrich, Theorem 8.1](https://wstein.org/papers/shark/shark.pdf#page=25),
   *Math. Comp.* 82 (2013), attributes this bound to Kato, Perrin-Riou and
   Schneider. The exceptional factors disappear prime by prime. Here it gives
   the upper bound on W at odd primes other than q, including N.
2. **`OrdinaryFormula`**, published. Let p be odd with good ordinary reduction
   and surjective action on E[p]. Require a multiplicative prime ℓ ≠ p with
   $p\nmid v_\ell(\Delta_{\min})$. Then
   $v_p(r_E)=v_p(\#\text{Ш}(E)c_E)$.
   [Skinner–Urban, Theorem 2(a)](https://www.math.columbia.edu/~urban/eurp/MC.pdf#page=3),
   *Invent. Math.* 195 (2014). The source uses a prime exactly dividing the
   conductor with ramified residual representation. The valuation test is the
   Tate uniformization formulation at a multiplicative prime away from p.
   The application is to W, using ℓ = N at ordinary primes dividing B away from 2Nq.
3. **`SupersingularFormula`**, preprint. For semistable E, take an odd prime
   p of good reduction with **$a_p(E)=0$** and the twist W by D as below,
   with $p\nmid D$. Then $v_p(r_W)=v_p(\#\text{Ш}(W)c_W)$.
   [Burungale–Skinner–Tian–Wan, v2, Corollary 10.2](https://arxiv.org/pdf/2409.01350v2#page=86).
   The final twist clause is read for the given associated elliptic curve and
   the analytic rank of the twist. This interpretation is explicit in the input.
   Trace zero is required even at 3. This equality covers the trace-zero case
   away from 2Nq.
4. **`AdditiveTwistFormula`**, preprint. For semistable E take a prime p ≥ 5
   dividing D with E good ordinary at p and surjective action on **W[p]**.
   Then $v_p(r_W)+2v_p(T_W)=v_p(\#\text{Ш}(W)c_W)$.
   [Banwait–Huang, v3, Proposition 2.9(1)](https://arxiv.org/abs/2601.16044v3)
   uses irreducibility on E[p]. Surjectivity on the twist suffices because a
   quadratic character twist preserves irreducibility. This gives the equality
   at p = q. Its source also uses Burungale–Skinner–Tian–Wan and Kato's descent.

In both twist inputs, D is a fundamental discriminant different from 1, every
prime dividing D is a good prime for E, and W is the specified twist with integral
parameters of discriminant D. This spells out coprimality with the conductor and
fixes the presentation. The source readings and normalizations above are for human
review. Lean proves the implications from the written propositions.

## Where the classical ingredients enter

The following map points to proofs in the workshop and its pinned dependencies.

* **Gross's trace and central value identities.** The specializations of
  [Gross (1987)](https://celebratio.org/Gross_BH/article/1029/), Propositions
  6.4 and 11.2, use the optimal embedding counts in
  [LevelsGrossSmall](../Corners/Embeddings/LevelsGrossSmall.lean),
  [LevelsGrossMed](../Corners/Embeddings/LevelsGrossMed.lean) and
  [LevelsGrossLarge](../Corners/Embeddings/LevelsGrossLarge.lean).
  The four `gross_formula_N` proofs are in
  [Q17Gross](../GrossPrime/Q17Gross.lean), [Q73Gross](../GrossPrime/Q73Gross.lean),
  [Q89Gross](../GrossPrime/Q89Gross.lean) and [Q113Gross](../GrossPrime/Q113Gross.lean).
* **Normalization and continuation.** [GrossTwistInputs.L_twist_eq](../Corners/ShaAmplitude/Package.lean)
  combines the Gross identity, Petersson norm and degree relation, Brandt mass
  of the eigenvector, base central value and twist period. The concrete proofs
  `inputsN`, `analyticN` and `kappa_t_sq_lambda_inputsN` are in the level packages
  [17](../Corners/ShaAmplitude/Package1719.lean), [73](../Corners/ShaAmplitude/Package73.lean),
  [89](../Corners/ShaAmplitude/Package89.lean) and [113](../Corners/ShaAmplitude/Package113.lean).
  [GrossCentral](../Corners/InertTwists/GrossCentral.lean) passes to every entire continuation.
* **Nonvanishing and descent.** [ClassObstruction](../Corners/InertTwists/ClassObstruction.lean)
  combines oriented embedding counts and the class-number parity obstruction.
  [HalfAmplitude](../Corners/InertTwists/HalfAmplitude.lean) proves the mod-four congruence.
  [TateSquare](../Corners/InertTwists/TateSquare.lean),
  [PrimeTwistBSD](../Corners/InertTwists/PrimeTwistBSD.lean) and
  [OddBSD](../Corners/InertTwists/OddBSD.lean) supply the
  rank statement, absence of 2-torsion in Ш and the remaining cardinality test.
  [FamilyFactors](../Corners/InertTwists/FamilyFactors.lean) proves the local
  and rational factors used in the cancellation.
* **Finiteness.** [CompleteTower](../Corners/InertTwists/CompleteTower.lean)
  and [TraceLattice](../Corners/InertTwists/TraceLattice.lean) give the
  Heegner–Kolyvagin bounds using an auxiliary trace coordinate.
  [TraceNonvanishing](../Corners/InertTwists/TraceNonvanishing.lean) supplies
  an infinite-order point, [TraceSelmer](../Corners/InertTwists/TraceSelmer.lean)
  assembles the result, and [FourNonvanishing](../Corners/InertTwists/FourNonvanishing.lean)
  specializes it. The auxiliary coordinate used to prove finiteness has **not**
  been identified with the Gross amplitude.
* **Conditions for the four inputs.** [BaseCurves](../External/BaseCurves.lean),
  [Reduction](../External/Reduction.lean), [Ordinary](../External/Ordinary.lean)
  and [OddImage](../Corners/InertTwists/OddImage.lean) prove the local and residual
  facts. [parts_of_cited](../External/Criterion.lean) and
  [order_of_parts](../External/Statement.lean) assemble the prime-by-prime bounds.
* **BSD vocabulary.** [Statements](../BSDBridge/Statements.lean) adapts
  [Google DeepMind's formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/1888ddd409b7063999cf825847611f92f786f481).
  [Tau Ceti](https://github.com/TauCetiProject/TauCeti) proves Mordell–Weil in
  `AlgebraicGeometry/EllipticCurve/MordellWeil/FinitelyGenerated.lean`.
  [InvariantsBridge](../BSDBridge/InvariantsBridge.lean) identifies the period
  and Tamagawa product. [ShaBridge](../BSDBridge/ShaBridge.lean) identifies
  the two cohomological constructions of Ш.

## Checks and attribution

The selected Lake project is `tau-track`. The [comparator](comparator.json)
and [metadata](formalization.yaml) are beside the Challenge. The compared
modules are `TauTrack.BSDFamilies.Challenge` and `TauTrack.BSDFamilies.Solution`.
The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.
The [original verification record](../External/docs/verification.md) covers the
workshop declarations. See [checks.md](checks.md) for this entry's commands,
build costs and comparison status. The metadata was checked locally by the drafter
against the formalization.yaml v0.4 schema.

The [inventory](inventory.md) counts 3,421 transitive Mathlib sources for the
Challenge and no project imports. The statement file fits the hard limits and
exceeds the [Palomar §2.2 advisory thresholds](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md#22-challenge-and-solution-modules).
[Repository-wide module conformance](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md#lean-source-requirements)
holds in the entry's own repository. To check the generated checkout from the
matching workshop root, run `python3 scripts/entry_repo.py check bsd-families /path/to/entry`.
The rendered page and the registry's own checks still need verification.
The [submission guide](https://github.com/PalomarRegistry/PalomarServer/blob/main/public/llms.txt)
describes preflight.

Richard Morley-Smith directed the workshop. ChatGPT (Codex) drafted the entry and its
proofs using the workshop's earlier work with Claude and Gemini. Claude ported
the library to the module system, arranged the build order and revised
[one Tau Ceti proof](../../replay-check/README.md#the-fix) for kernel replay.
The documents incorporate an independent review of the draft. Review of the completed proof
files is pending. The repository uses [Apache-2.0](../../../LICENSE).
