# The odd part of Ш for four prime-twist families

17 December 2026 · STRUCTURES 1.357–1.359 · Lean on `codex/torsion-families`

Take one of 17a1, 73a1, 89b1 and 113a1 of conductor p. As in
[the weak BSD proof](PRIME-TWIST-FAMILIES.md), let q be prime, q ≡ 3 modulo 4,
(p/q) = −1, D = −q, and W = Eᴰ. Write A for the integral Gross amplitude
`amp17 D`, `amp73 D`, `amp89 D` or `amp113 D` with the workshop's sign convention.

The four theorems `odd_twist17`, `odd_twist73`, `odd_twist89`, `odd_twist113`
in [OddBSD.lean](../tau-track/TauTrack/Corners/InertTwists/OddBSD.lean)
give `FamilyData W A`. The unconditional results include

    #W(ℚ) = 2,    ∏ cᵥ = 4,    A ≡ 2 (mod 4),    Ш(W)[2] = 0.

Put B = |A/2| and N = B². The following equivalences are proved in Lean.

    StrongBSD(W)  ↔  #Ш(W) = N
                  ↔  for every odd prime ℓ, with m = vℓ(B),
                       #Sel_{ℓ^(2m+1)}(W/ℚ) = ℓ^(2m).

The second line involves infinitely many primes. Each test is finite.
For ℓ ∤ B it says that the ℓ-Selmer group is trivial. For m = 1 the test
asks for ℓ² elements at ℓ³. The formula neither assumes that Ш is finite
nor establishes the Selmer orders. Those orders are the remaining question.

## 1. Where the factor four goes

For the first Neumann–Setzer model put u = 4k+1 and P = u²+64 = p.
For 17a1 put u = −15 and P = 17². The target of the two-isogeny is

    y² = x (x² − 2uD x + P D²).

Its rational point (0,0) is the unique nonzero rational point of order two.
If this point were twice a rational point, the tangent at that point would
pass through the origin. Its abscissa x and slope s would satisfy
x² = Pq² and s² = 2x + 2uq. When P is prime, the abscissa is impossible.
When P = 17², the slope would square to 4q or −64q. This excludes order four.

[OddImage.lean](../tau-track/TauTrack/Corners/InertTwists/OddImage.lean)
proves that the quadratic twist preserves full residual image. A square root
of D gives the isomorphism over the separable closure. The sign by which
Galois acts on that root twists the torsion representation. The rotation
argument of `Corners/BSD99/RhoBar99` recovers surjectivity. In particular −1
acts on ℓ-torsion for every odd prime ℓ, which excludes odd rational torsion.
This proof allows ℓ = p or q. Together with rank zero this gives exactly
two rational points.

The integral twist has discriminant −P²q⁶. At q the reduction is I₀*.
The residue cubic on the short model is X((X+u)²+64), with exactly one root
since −1 is nonsquare. Thus c_q = 2. At p the types are I₂ and, for 17a1,
nonsplit I₄. Both give c_p = 2. Away from these places the integral model
has good reduction, including at 2. This proves the cancellation
`ArithmeticFactors.quotient`. It applies to every first Neumann–Setzer model
of prime conductor with these conditions on q, independently of the four
analytic calculations.

The orbit congruence gives 8 ∣ U A − 4h(D), where U is the number of units.
Gauss's genus theory gives h(D) odd. Since U is 2 or 6, the result is
A ≡ 2 modulo 4 even for D = −3. This is the analytic reason the predicted
order is odd. The descent proof of Ш[2] = 0 is independent of this congruence.

## 2. Why one more power suffices

Multiplication by an odd integer d acts as the identity on W(ℚ). Kummer
exactness therefore gives `oddSelmerEquiv`, an additive equivalence
between Sel_d and Ш[d]. The latter is finite at each fixed d > 0.

Let G be a torsion group with G[N] finite. For each prime ℓ write e = vℓ(N).
Suppose #G[ℓ^(e+1)] divides ℓ^e. An element whose order had ℓ-part greater
than ℓ^e would have a multiple of order exactly ℓ^(e+1), contradicting that
bound. With these bounds at every prime, every element is killed by N.
Thus G = G[N] is finite, and the tested groups are exactly its primary parts.
This proves both the divisibility and the equality criteria in
[PrimaryTest.lean](../tau-track/TauTrack/Corners/InertTwists/PrimaryTest.lean).

Apply this to Ш, using torsion in H¹ and the known test at 2. In Lean,
`Nat.card` is zero for infinite groups. Zero cannot equal N or divide the
positive target at any prime. The proof uses no conjectural finiteness.

## 3. The Kolyvagin inputs before the nodal calculation

[DeepBounds.lean](../tau-track/TauTrack/Corners/InertTwists/DeepBounds.lean)
applies the workshop's arbitrary-depth theorem for sign −1. For an odd prime
ℓ, the auxiliary imaginary quadratic field K may depend on ℓ. The hypotheses
of `DeepInput.of_twist` include the following.

* K has discriminant different from −3 and −4, and q is unramified in K.
* A compatible ring class Heegner system over K has trace y and sign −1,
  with the exceptional set {p,q}. The point y lies outside ℓ^(m+1) W(K).
* At each place w over p, `GoodOrVanishingAtPow W ℓ w` holds.

The residual image, good reduction outside {p,q} over both fields and
the local argument above q are supplied. For the latter, change the generator
of the quadratic order to give trace qt and norm divisible by q. The
coefficients then have valuations at least (1,1,2,2,3). Modulo q⁷ the
discriminant agrees with 16 times the discriminant of the cubic on the
right of the equation. Its valuation is six, so Tate's algorithm stops at
I₀*. The argument of `Corners/BSD99/LocalThree99` now applies. In unramified
extensions doubling sends every point into the subgroup of nonsingular
reduction. This works at every odd modulus, including powers of q. See
[TwistLocal.lean](../tau-track/TauTrack/Corners/InertTwists/TwistLocal.lean).

Given the inputs at every odd prime, `FamilyData.upper_of_deep` proves
finiteness of Ш and #Ш ∣ N. Then `FamilyData.strong_iff_lower_of_deep`
leaves only reverse divisibilities at the finite set of primes dividing B.
[The nodal calculation](NODES-AND-SCALING.md) discharges the remaining
local condition, including when p ramifies in K. It supplies fields satisfying
the splitting conditions and allows arbitrary finite exceptional sets.
The [complete system](CONJUGATION-TWISTS.md) and [infinite-order trace](NONVANISHING-TWISTS.md)
now give finiteness. The bound by the predicted order remains open.
The [exponent and local tests](ODD-TRACES.md) give a single odd level
from the normalized height. With the trace inclusion, the test at a prime
of B needs only depth m.

## 4. What the Gaussian graphs detect

The side discussion suggested retaining the integral graph lattice before
reducing modulo two. At i put H = [E × 0] + [0 × E] and J = classD4.
The two graphs have coordinates H + J and H − J. Their span M has index two
in ℤH + ℤJ. In the ambient reduction both graphs have the same image.
In M/2M they are independent.

[GraphBridge.lean](../tau-track/TauTrack/Corners/InertTwists/GraphBridge.lean)
proves an equivariant identification with the short target's 2-torsion.
Choose i in a characteristic-zero extension of ℚ. Send the graphs to
(D(u+8i),0) and (D(u−8i),0). Their sum is (0,0). Conjugation exchanges
the basis vectors. The invariant line is the diagonal, and the augmentation
has no invariant section. Away from two, sum and difference split the
permutation action into the trivial and sign characters.

The character here is the one of ℚ(i). Inertness in ℚ(√−q) is a separate
condition. The identification compares finite Galois modules. It supplies
neither a geometric specialization map nor a comparison of Selmer conditions.

For the reverse divisibility see [the singleton criterion](DERIVATIVE-LOWER.md).
It uses two rational Selmer classes obtained by descending fixed
multiples of Kolyvagin classes.

## Verification and sources

After the earlier [family builds](PRIME-TWIST-FAMILIES.md#verification-and-attribution),
build the following modules under `TauTrack.Corners.InertTwists` one per
capped Lake call from `tau-track`.

1. OddImage, GraphBridge, TwistTorsion, TwistTamagawa, PrimaryTest
2. OddSelmer, HalfAmplitude, FamilyFactors, OddBSD
3. DeepBounds, TwistLocal

Run `lake env lean ../scripts/check-odd-twists.lean` under the same cap.
The combined audit covers 23 application modules and 21 embedding modules.
Separate `#print axioms` checks cover 171 public application theorems.

The proofs use Tau Ceti, Mathlib and the workshop, especially Gemini's T022,
S75 and HodgeRho, BSD99, NeumannSetzer, Kolyvagin and KolyvaginDeep. The
classical sources include Gauss's genus theory, Gross (1987), Serre (1972),
Tate's algorithm (1975), Silverman III.2 and X.4–5, Kolyvagin (1990) and
Gross (1991). The fixed-vector proof adapts the workshop's
`KolyvaginDeep/Main.torsion_over_rat_eq_zero`. No external Lean code was added.
