# When a class number prevents central vanishing

17 December 2026 · STRUCTURES 1.353–1.354 · First review on `codex/t022-review`

**Result.** Let D be a negative prime discriminant and let p be inert in the corresponding
quadratic field. For each of the four forms of 17a1, 73a1, 89b1 and 113a1, taking p to be
its level, the twist has analytic order zero at 1. This uses no bound on |D|. For example,
one may take D = −q for any prime q ≡ 3 (mod 4) satisfying the inertness condition.

The proof has two independent ingredients. Genus theory makes the class number odd.
An Eisenstein congruence forces a vanishing twist in each of these families to have even
class number. Both use the same imaginary quadratic field.

The five application files are in [Corners/InertTwists](../tau-track/TauTrack/Corners/InertTwists/).
All results below marked **Lean** are on the review branch. The underlying optimal embedding
theorems are Gemini's T022. The development here uses the workshop's existing proofs of
Gross's formula and genus theory, and the pinned Tau Ceti library.

## 1. The two kinds of vanishing

A point of discriminant D contributes to a configuration at p through an optimal embedding.
The vector e(D) records the number of actual embeddings in each order. The amplitude
t_D = Σᵢ ψᵢ eᵢ(D) measures one eigenvector against this distribution.

* **The entire vector vanishes.** By Eichler's count this occurs exactly when p splits.
  The equality `parityBit_of_classList` holds for every supplied class list and every
  negative fundamental D. Interpreting the bit as a root number uses coprimality with p
  and the sign of the base form. At a ramified prime the count is nonzero too.
* **The projection vanishes.** For inert p there are embeddings. Positive and negative
  contributions to t_D can still cancel. At level 17 the condition is e₀ = e₁.
  In a larger space a single linear equation generally cuts out a hyperplane.

**Lean.** [Parity.lean](../tau-track/TauTrack/Corners/InertTwists/Parity.lean)
gives the indicator at 11, 17, 19, 67, 73, 89, 109 and 113. The previous finite tables
remain useful as examples. Level 37 has a separate presentation.

## 2. What the unit weights do

Write h(D) for the field class number, U for the full number of quadratic units and
wᵢ for half the number of units in the ith quaternion order. Inertness gives two
orientations. Conjugation exchanges them over each order. Let nᵢ count the orbits in
one orientation. Eichler's count and orbit–stabilizer give

    Σᵢ nᵢ = h(D),             U eᵢ = 4 wᵢ nᵢ.

Here the two factors of 2 come from the pair of orientations and the size 2wᵢ of
the quaternion unit group. Thus nᵢ counts classes and eᵢ counts embeddings.
With Fᵢ = wᵢ ψᵢ we have

    U t_D = 4 Σᵢ Fᵢ nᵢ.

Suppose Fᵢ ≡ c (mod m) for every i. Subtracting 4c h(D) gives a multiple of 4m.
If c is coprime to m, vanishing forces m ∣ h(D). The full unit factor handles
D = −3, −4 as well. For D < −4, U = 2 and the congruence reduces to
t_D ≡ 2c h(D) (mod 2m).

**Lean.** [ClassObstruction.lean](../tau-track/TauTrack/Corners/InertTwists/ClassObstruction.lean)
proves `exists_oriented_counts`, `amplitude_congruence` and
`dvd_classNumber_of_zero_amplitude` for an arbitrary class list. The integral eigenvector
and the common residue are explicit inputs. Each row below checks that residue for its
specific vector and uses the nonzero base value and T022 to pass from t_D to the twisted L-value.

| Form | m | c | Necessary condition for central vanishing at inert D |
|---|---:|---:|---|
| 11a1 | 5 | 2 | 5 divides h(D) |
| 17a1 | 4 | 3 | 4 divides h(D) |
| 19a1 | 3 | 2 | 3 divides h(D) |
| 73a1 | 2 | 1 | 2 divides h(D) |
| 89b1 | 2 | 1 | 2 divides h(D) |
| 113a1 | 2 | 1 | 2 divides h(D) |

The six moduli agree with the torsion orders in [Torsion.lean](../tau-track/TauTrack/Corners/Trace/Torsion.lean).
The implication is one-way. The general congruence assumes a common residue and makes
no universal assertion about the torsion of other curves.

Gauss's genus count `GrossGenusTheory.card_clK_two_torsion` gives a trivial 2-torsion
subgroup when the decomposition into prime discriminants has one member. Cauchy's
theorem gives odd class number. The four even moduli in the table therefore exclude
central vanishing. The Lean conclusions are `ord_twist{p}_of_primeDiscriminant`.

## 3. Looking back at −30199

At level 17 we have w = (3,1) and ψ = (1,−1). The earlier slice computations give
e = (120,120). With U = 2 the two multiplicities are (20,60). Their sum gives
h(−30199) = 80. The ratio 1 to 3 is exactly what makes the two contributions cancel.

**Lean.** [RungFour.lean](../tau-track/TauTrack/Corners/InertTwists/RungFour.lean)
proves `classNumber_m30199` and `rung4_unconditional`. The latter combines the existing
four independent points, coefficient matching and analytic order at least two, now
using `grossProp64_17_all`. Neither lower bound determines the other.

The next algebraic test is the 2-isogeny from y² = x(x−16D)(x+D) to the model with
coefficients (30D, 289D²). The first model has four rational 2-torsion points including
the origin. The [candidate quartic sets](../scripts/numerics/corners/inert17_descent.py) at −30199 have sizes 16 and 4 after residue
exclusions. A proof that every locally soluble class belongs to those sets would give
4 · 2ʳ ≤ 16 · 4 by `CongruentDescent.two_pow_finrank_mul_natCard_le`, followed by
rank transport. This is a proposed descent, outside the Lean results above.
Analytically, reaching order at least four requires proving that the second derivative vanishes
and using the even functional equation.
A nonzero fourth completed moment could supply an upper bound.

## 4. The precise remaining BSD statement

**Lean.** [TateSquare.lean](../tau-track/TauTrack/Corners/InertTwists/TateSquare.lean)
uses T022 to remove the individual Gross Proposition 6.4 hypothesis at 17, 19, 67, 73, 89, 109 and 113.
For negative odd fundamental D with p inert and t_D ≠ 0 it gives

    BSD(Eᴰ) ∧ Ш finite  ↔  rank Eᴰ(ℚ) = 0 ∧ Ш finite ∧ #Ш · ∏ cᵥ / #tors² = t_D² / 4.

At 17, 73, 89 and 113 the prime-discriminant versions discharge t_D ≠ 0 too.
At 17 and 19 the comparison also covers D = 4m with m odd, using the existing even models.
Level 11 already has the odd case in `EveryD11`. The calculations for 8 ∣ D depend
on the minimal model. For example, `TwistEven11` has a denominator of 8 in that case.

**Lean.** [Corners.lean](../tau-track/TauTrack/Corners/InertTwists/Corners.lean)
discharges Eichler's relation with u = U/2. When only a single vertex c is occupied,
the comparison has right-hand quotient (ψ_c w_c h(D) / u)². The instances require
single-vertex support, and at 67 and 109 a nonzero coordinate. The other five
vectors are nonzero on every vertex.

The [family descent](PRIME-TWIST-FAMILIES.md) now proves rank zero and Ш[2] trivial
for the four odd prime-discriminant families. Rank zero remains a separate task at other D. In particular, the analytic square by itself supplies no count of Ш.
For the existential Siegel–metaplectic conjecture the tower witness must also be constructed.
See [the statement](../tau-track/TauTrack/GrossZagier/SiegelMetaplecticBSD.lean).

## 5. Review of T022

**Disposition.** The reviewed source at `13a038fb` passes the independent checks on
the workshop base `023c5fed`. T022 was subsequently merged into main by PR 34 at `dcb95bf9`.

* `ClassList` includes a row-zero identity for every positive norm, a norm-one
  separation condition and lattice and ideal data. It supplies neither the optimal
  embedding identity nor the height-form coefficient identity. The 13 level files
  supply concrete witnesses. A general result taking a class list does not construct
  such a list at every prime.
* `IsOptimalEmb` specifies the inverse image of the quaternion order.
  `classList_natCard_optEmb_eq_ncard_ternSet` relates its cardinality to the ternary
  count for fundamental D. The `glueAll{p}_spec` lemmas identify the actual matrices.
* `eichler_E1` and `eichler_E2` assume p² ∤ d. The divisible case is treated separately.
  `trace_brandtMatrix_eq_shapeSide` applies for every positive m, including p ∣ m.
* `grossProp64_of_classList` proves equality of all coefficients, including the constant
  term. The general central-value theorem still uses a Hecke sequence, reality of
  coefficients and a certified eigenline. The level files furnish these where used.
  The counts are 13 levels for Proposition 6.4, ten for the Gross formula and eight
  for the nonvanishing criterion with the base central value discharged.

All 21 T022 modules were absent from the new build directory at the start. Existing
dependency caches were reused, and Lake rebuilt changed dependencies. Each module was
built in its own call with MemoryMax=8G and MemorySwapMax=0. The 21 Lake calls took 551.53 seconds in total, ranging from 5.61 to 165.05 seconds
including dependency rebuilds. The 479 public theorem
statements were checked with `#print axioms`. The T022 audit covered 1,323 constants
including 1,203 theorem declarations. Only `propext`, `Classical.choice` and `Quot.sound`
occurred. The five applications passed the same checks on all 53 public theorems and
all 67 constants including 65 theorem declarations. The independent rerun of `optimal_embeddings.py` checked E1 and E2 on
651 pairs across 13 levels with −103 ≤ d ≤ −3.

The [audit script](../scripts/check-inert-twists.lean) checks all constants in both
namespaces. From `tau-track/`, under the same cap, build the five modules individually
in the order ClassObstruction, Parity, RungFour, TateSquare, Corners, plus
`TauTrack.Corners.Embeddings.LevelsEichler`, `LevelsTrace` and `LevelsGrossExtra`.
For the extended audit, also build [the seven follow-up modules](PRIME-TWIST-FAMILIES.md#verification-and-attribution)
before running `lake env lean ../scripts/check-inert-twists.lean`.

Classical links include Gauss's genus theory, Eichler's optimal embedding formula (1955),
Gross, *Heights and the special values of L-series* (1987), and the Eisenstein
congruence discussed in [RANK-BEYOND-THREE §5.2](RANK-BEYOND-THREE.md).
The application proofs and this review were prepared by OpenAI Codex. No new external
Lean source was copied into the workshop.
