# Four curves, one twisting field

17 December 2026 · STRUCTURES 1.355–1.356 · Lean on `codex/torsion-families`

Let p be the level of one of 17a1, 73a1, 89b1 and 113a1. Take a prime q ≡ 3
modulo 4 for which p is a nonsquare modulo q. Put D = −q and W = Eᴰ.
The workshop proves weak BSD for W, with both ranks zero and Ш(W)[2] trivial.
The [nonvanishing argument](NONVANISHING-TWISTS.md) also proves finiteness of Ш.
For any bound X there is a single q > X for which all four conclusions hold together.

[Class-field points](CLASS-FIELD-POINTS.md) give a second route to the
odd lower bound. The [character kernels](CHARACTER-KERNELS.md) predict
which fields to test. See [the tables](CLASS-FIELD-TABLES.md) for
the exact point certificates and the limits of this approach.

See [odd trace divisibility](ODD-TRACES.md) for the single Selmer level and
the remaining depth-one tests on normalized points.

The proof uses the same quadratic character twice. In the optimal embedding count,
χ_D(p) = −1 gives two orientations. At the twisting prime, the equality
χ_D(p) = (p/q) gives a local obstruction to a rational point on a descent quartic.
The analytic and arithmetic arguments meet only after each has determined its rank.

The Lean entry points are [PrimeTwistBSD.lean](../tau-track/TauTrack/Corners/InertTwists/PrimeTwistBSD.lean)
and [Simultaneous.lean](../tau-track/TauTrack/Corners/InertTwists/Simultaneous.lean).
The four individual theorems allow every integral presentation t² − 4n = −q.
The common subfamily uses t = 1 and n = (q + 1)/4.

## 1. What torsion measures

Write Fᵢ = wᵢ ψᵢ for the integral Brandt eigenvector. Fix a base curve E and
put T = #E(ℚ)ₜₒᵣₛ. At each of the six levels below the following tests on a
positive integer t are equivalent.

1. All the coordinates of F agree modulo t.
2. Every integral change x with Σᵢ xᵢ = 0 gives Σᵢ xᵢ Fᵢ ≡ 0 modulo t.
3. For every m > 0, the coefficient aₘ(E) agrees modulo t with
   σₚ(m) = σ₁(m) − p σ₁(m/p), with the second term zero if p ∤ m.
4. t divides T.

The second test is useful for CM classes. If a class moves from one vertex to
another, the change in the pairing is the difference of the two coordinates.
Conversely those elementary moves generate the full degree-zero lattice.
The test allows arbitrary signed changes. Actual CM distributions need not
realise all of them.

For the third test, pair row i of the integral Brandt matrix B(m) with
F − Fᵢ·1. The row sum is σₚ(m), and F is an eigenvector. Thus

    Σⱼ B(m)ᵢⱼ (Fⱼ − Fᵢ) = (aₘ(E) − σₚ(m)) Fᵢ.

Two coprime coordinates make Fᵢ invertible modulo any common congruence
modulus. This proves the implication for every m, including multiples of p.
A single coefficient then bounds the modulus from above.

| Level p | T | Witness ℓ | aℓ | ℓ + 1 − aℓ |
|---:|---:|---:|---:|---:|
| 11 | 5 | 2 | −2 | 5 |
| 17 | 4 | 2 | −1 | 4 |
| 19 | 3 | 2 | 0 | 3 |
| 73 | 2 | 2 | 1 | 2 |
| 89 | 2 | 2 | 1 | 2 |
| 113 | 2 | 3 | 2 | 2 |

[Precision.lean](../tau-track/TauTrack/Corners/InertTwists/Precision.lean) checks
the congruence modulo T on each vector, the coprime pair and this witness.
It derives maximality by the row identity. The torsion orders come from
independent arithmetic proofs. At 89 and 113 the calculation uses nsE1 itself,
so the curve in the torsion statement is the curve in the L-function.
This is a sufficient criterion for a general integral eigenline. The existence
of the lower congruence and a sharp witness in larger families is a separate question.

The [earlier class-number argument](INERT-TWISTS.md#2-what-the-unit-weights-do)
now has a direct interpretation. Modulo T the total number of oriented classes
determines their pairing with F up to a unit. For the four even T in the table,
the odd class number of a prime discriminant rules out cancellation.

## 2. Returning by the dual isogeny

For a rational 2-isogeny φ from A to B the return map is the dual φ̂.
Both composites are multiplication by 2. The two rational kernels have order
two. The kernel and cokernel formula in Tau Ceti, together with Mordell–Weil,
gives the identity in [SharpDescent.lean](../tau-track/TauTrack/Corners/InertTwists/SharpDescent.lean).

    [A(ℚ) : φ̂ B(ℚ)] [B(ℚ) : φ A(ℚ)] = 4 · 2ʳ.

Indeed [A(ℚ) : 2A(ℚ)] = 2ʳ #A(ℚ)[2]. The same factor #A(ℚ)[2] occurs
on the other side and cancels. This matters when only one nonzero point of
order two is rational. Upper bounds with product four force r = 0 and equality
in both Kummer bounds. Exactness then kills both isogeny kernels on Ш, and
the composite kills no nonzero element of Ш[2].

## 3. Why the same proof works at 17

Put u ≡ 1 modulo 4 and P = u² + 64. The curves in the descent have the form
y² = x(x² + ax + b).

| Model | a | b |
|---|---:|---:|
| A | uD | −16D² |
| B | −2uD | PD² |

For u = −3, 5, −7 the factor P is 73, 89, 113 respectively. The argument works
for **every** prime P of this form on both Neumann–Setzer models, with q ≡ 3
modulo 4 prime and (P/q) = −1. For u = −15, P is 17². The relevant
nonsquare is 17. [TwistModels.lean](../tau-track/TauTrack/Corners/InertTwists/TwistModels.lean)
gives the rational coordinate changes, including the translation at 17.

A descent class has a squarefree representative d dividing b. Its quartic is

    z² = d x⁴ + a x² y² + (b/d) y⁴.

At 2 the existing test excludes even d on A. On B the negative discriminant
excludes negative d over the reals. At q, scale x and y so at least one is a
unit. For q dividing d, the three coefficients are divisible by q, hence
q divides z. Divide by q and reduce. A nontrivial zero would make the
discriminant of the resulting binary quadratic in x² and y² a square.

* On B that discriminant is −256. This excludes q on B in both cases.
* On A the discriminant is P. For P prime this excludes q on A.
* For P = 17² the extra classes ±q on A remain possible. On B the class
  d = 17 is excluded by the two unit charts at q, since both endpoints
  after normalization are 17, a nonsquare.

| P | Candidates on A | Candidates on B | Product bound |
|---|---|---|---:|
| p | ±1 | 1, p | 4 |
| 17² | ±1, ±q | 1 | 4 |

The local arguments are in [MixedQuartic.lean](../tau-track/TauTrack/Corners/InertTwists/MixedQuartic.lean)
and [TwistDescent.lean](../tau-track/TauTrack/Corners/InertTwists/TwistDescent.lean).
They extend the workshop's congruent-number descent to the middle term ax²y².

## 4. The same primes and the same divisor sum

All four levels are 1 modulo 4. Quadratic reciprocity changes (p/q) to (q/p).
The residue 159 is 3 modulo 4 and a nonsquare at all four levels.
It is coprime to 4 · 17 · 73 · 89 · 113 = 49,922,948. Dirichlet's theorem
on primes in progressions therefore applies. The progression is sufficient,
and each individual theorem uses just its own nonsquare condition.

The June experiment `PythonAndVisualizations/hsln_langlands.py` used the
Dirichlet convolution of 1 with a quadratic character to count ideals.
The workshop's [Rankin–Selberg proof](../tau-track/TauTrack/GrossZagier/RankinSelbergOne.lean)
uses exactly r_K(m) = Σ_{d∣m} χ_D(d). The theorem `rankinSelberg_eulerProduct_eq`
also accounts for the correcting Euler factor and the bad primes.

At an inert p, r_K(p) = 0 and r_K(p²m) = r_K(m) for **every** m.
The alternating sum at p gains two terms of opposite sign. Multiplicativity
extends the identity to arbitrary indices. This is an exact scaling law for the
ideal count. The ternary lattices in the embedding calculation have three
coordinates. That fact alone gives no middle-thirds construction or Cantor set.

## 5. The remaining arithmetic equality

With the workshop's definitions of weak and strong BSD, `PrimeTwistBSD.strong_iff`
gives exactly

    StrongBSD(W) ↔ #Ш(W) · ∏ᵥ cᵥ / #W(ℚ)ₜₒᵣₛ² = t_D² / 4.

Here # uses Lean's Nat.card. An infinite Ш would give zero on the left of the
numerical equality, whereas t_D is nonzero. Thus the equality itself implies
finiteness. The infinite-order trace now gives finiteness and odd order
independently. The exact order remains open in general.

[The odd Selmer comparison](ODD-SELMER.md) proves that the local product
is four, rational torsion has order two and the amplitude is 2 modulo 4.
Thus the exact target is #Ш = (t_D/2)². The comparison gives one finite
Selmer test per odd prime and identifies the remaining Kolyvagin inputs.

## Verification and attribution

From `tau-track/` build the five modules in [the first review](INERT-TWISTS.md#5-review-of-t022),
then MixedQuartic, SharpDescent, TwistDescent, TwistModels, PrimeTwistBSD, Precision
and Simultaneous under `TauTrack.Corners.InertTwists`, one per capped Lake call.
Run `lake env lean ../scripts/check-inert-twists.lean` under the same cap.
The first family audit checked 184 declarations in the 12 application modules and
1,323 in the 21 embedding modules. Separate `#print axioms` checks covered the 87
public application theorems. Only propext, Classical.choice and Quot.sound occurred.

The proofs use the workshop, Gemini's T022, Tau Ceti and Mathlib. The classical
inputs include Gauss's genus theory, Eichler's embedding count, Gross (1987),
Mazur's Eisenstein ideal (1977), descent by 2-isogeny as in Silverman, *The
Arithmetic of Elliptic Curves*, X.4 and X.6, and Dirichlet's theorem.
The index argument uses Tau Ceti's isogeny cokernel formula and its finitely
generated group index calculation adapted from Michael Stoll's EllipticCurves.
No new third-party Lean source was imported.
