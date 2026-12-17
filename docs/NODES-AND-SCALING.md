# Multiplicative reduction, auxiliary fields and a common square scaling

17 December 2026 · STRUCTURES 1.360–1.362 · Lean on `codex/torsion-families`

For the four families of [the odd Selmer calculation](ODD-SELMER.md), all
local vanishing conditions of the arbitrary-depth descent now hold over
any quadratic field unramified at the twisting prime q. This includes
the nonsplit node at 17. The auxiliary fields can be chosen to split
any prescribed finite list of rational primes. They can also be chosen
so that the same scaling of the coefficient index preserves a family of
Rankin–Selberg counts exactly and several Hecke sequences modulo their
respective precisions.

## 1. What happens to a node under base change

Let V be an integral Weierstrass equation. At a prime p with p ∤ c₄ and
n = vₚ(Δ) > 0, the special fibre is nodal. The equation is minimal because
c₄ is a unit. Write E₀ for the points reducing to nonsingular points. Tate's
algorithm and the point-index theorem in Tau Ceti give the following rule.

| Tangents over the residue field | Index [E : E₀] for type Iₙ |
|---|---:|
| Split | n |
| Nonsplit | gcd(2,n) |

A nonsplit I₄ can acquire index four after a residue extension. Knowing its
initial Tamagawa number two would therefore be insufficient. The useful
invariant is the inclusion **nE ⊆ E₀**, valid in both rows. The proof uses
Lagrange's theorem on the quotient.

Under a base change of ramification index e, a uniformizer has valuation e.
A discriminant equal to a unit times the nth power of that uniformizer has
valuation en. The unit c₄ stays a unit. In a quadratic field e is 1 or 2.
After that, every unramified layer has the same valuation en, even if the
tangents split. Consequently en kills the component quotient throughout
the tower. For odd m coprime to n it is coprime to m throughout the tower.

The unramified norm argument from `Corners/BSD99` now applies. After
multiplication by en the point lies in E₀, where a norm-zero point is a
Frobenius coboundary. Coprimality removes this multiplier on the descent
class. This proves local vanishing even at residue characteristic dividing m.

Lean entry points in [NodeIndex](../tau-track/TauTrack/Corners/InertTwists/NodeIndex.lean)
are `node_index`, `scale_valuation` and `node_nsmul`.
[NodeDescent](../tau-track/TauTrack/Corners/InertTwists/NodeDescent.lean)
proves `node_vanish_local` and `node_vanish`. A singular point of the
residue cubic is obtained from its vanishing discriminant.

## 2. An all-places statement

[SemistableTwist](../tau-track/TauTrack/Corners/InertTwists/SemistableTwist.lean)
proves `semistable_twist_vanish`. Suppose

* gcd(c₄(V), Δ(V)) = 1,
* q is a prime congruent to 3 modulo 4 and q ∤ Δ(V),
* t² − 4b = −q and W is the twist presented by t and b,
* K is quadratic and q ∤ disc K,
* m is odd and coprime to each positive vₚ(Δ(V)).

Then `DescentClassesVanishAt W m w` holds at every finite place w of K.
The number of bad primes of V is unrestricted. At an old node the twist
multiplies c₄ and Δ by units. At q the earlier I₀* proof applies. Everywhere
else the discriminant remains a unit.

For |Δ(V)| = p^(2^a), any odd m works. The two Neumann–Setzer models have
exponents 2 and 1. The model 17a1 has exponent 4. This part uses q ≠ p
and needs no nonsquare condition on p modulo q. The stronger hypothesis
(p/q) = −1 enters the rank and amplitude arguments.

## 3. The global input still needed

[GlobalInput](../tau-track/TauTrack/Corners/InertTwists/GlobalInput.lean)
provides `local_twist17`, `local_twist73`, `local_twist89`, `local_twist113`
and `LocalFamily.of_global`. Put B = |A/2| for the Gross amplitude A.
For each odd prime ℓ the remaining input to the Kolyvagin upper bound is

1. an imaginary quadratic field K of discriminant different from −3 and
   −4, unramified at q, and an embedding into the separable closure,
2. a compatible sign −1 ring class Heegner system of arbitrary depth,
   with a finite exceptional set and good reduction outside it,
3. a trace y outside ℓ^(vℓ(B)+1) W(K).

The field and exceptional set may vary with ℓ. The exceptional set may
include auxiliary primes from a construction. `GlobalInput.of_mul` allows
a multiplier prime to ℓ. The theorem `trace_bound` gives a sufficient
condition for the third item. An integral additive coordinate φ on W(K)
with φ(y) dividing the nonzero A/2 would work at every prime for that y.
No such coordinate or point system is assumed to exist unconditionally.

Given those inputs at all odd primes, Ш is finite and #Ш divides B².
Strong BSD then requires reverse divisibilities only at primes dividing B.

The next comparison is with `HeegnerDenom/SystemHeckeDeep`. Its two-prime
cover supplies the right shape of multiplier and exceptional set, but its
constructor assumes a prime level and a class-number-one base datum.
The twist conductor has a square factor q². One possible route to investigate
is projection by the twisting character from a system at the original level
and conductor qf. This would require the relevant ring class field inclusion,
descent to the twist, compatibility with the trace and Frobenius relations,
and control of the resulting trace. The coefficient result below does not
supply these point identities.

## 4. Ramanujan's τ and all six torsion moduli

The distinction between coprime multiplicativity and repeated prime factors
is essential. For a prime r, τ(r²) = τ(r)² − r¹¹. More generally the Hecke
recurrence at r has the form

    f(r^(j+2)) = f(r) f(r^(j+1)) − a f(r^j).

If f(r) ≡ 0 and a ≡ −1 modulo t, then the exponent sequence has period
dividing two. Coprime multiplicativity gives f(r²m) ≡ f(m) at every index m,
including multiples of r. This is `hecke_square_scale` in
[TauScaling](../tau-track/TauTrack/Corners/InertTwists/TauScaling.lean).

Van der Pol's identity in `SerreDerivative/QExpansion` gives
τ(n) ≡ n² σ₃(n) modulo 60. For each factorization n = db, the elementary
identity d⁵ ≡ 25d³ + 36d modulo 60 gives

    n² d³ = b² d⁵ ≡ 25 n² d + 36 n b   (mod 60).

Sum over d and reflect b = n/d in the second term. The result is

    τ(n) ≡ w(n) σ₁(n)   (mod 60),      w(n) = 25n² + 36n.

The weight is multiplicative modulo 60. It reduces to n² modulo 12 and
n modulo 5. For **each** divisor t of 60 and prime r, the exact criterion is

    [∀ m, τ(r²m) ≡ τ(m) (mod t)]  ↔  r ≡ −1 (mod t).

For necessity, test m = 1. Multiplying w(r²)(1+r+r²) − 1 by
r² − (1−r⁴)(r+1) recovers r+1 modulo 60. The finite polynomial check avoids
division at nonunits. Sufficiency uses the recurrence above.

For each row below, aₘ(E) denotes the mth L-series coefficient of the
**base** curve. The earlier Brandt congruence gives aₘ(E) ≡ σ₁(m) − N σ₁(m/N)
modulo t, with the second summand omitted if N ∤ m. Since N ≡ 1 modulo t,
`six_tau` proves, for every positive m,

    τ(m) − [N ∣ m] τ(m/N) ≡ w(m) aₘ(E)   (mod t).

| Level N | 11 | 17 | 19 | 73 | 89 | 113 |
|---|---:|---:|---:|---:|---:|---:|
| Rational torsion order t | 5 | 4 | 3 | 2 | 2 | 2 |
| w(m) modulo t | m | m² | m² | m² | m² | m² |

The coefficient aₘ(E) itself is invariant modulo t under m ↦ r²m whenever
r ≡ −1 modulo t and r ∤ N. This follows directly from the divisor sum
recurrence and remains true when w(m) cannot be cancelled.

## 5. One progression, two quadratic fields

Choose any positive M, for example the product of the six levels times q².
[CommonScale](../tau-track/TauTrack/Corners/InertTwists/CommonScale.lean)
proves `exists_common_scale` for primes q ≡ 3 modulo 4. Dirichlet supplies
arbitrarily large primes r ≡ −1 modulo 60qM. The two discriminants serve
different purposes.

* At **−r**, every prime N dividing 15qM splits. For u = (r+1)/4 the
  polynomial X² − X + u reduces to X(X−1) at N. The bound r > 4(15qM)²
  separates the two ideal classes at every order of conductor prime to N.
  This is [Auxiliary](../tau-track/TauTrack/Corners/InertTwists/Auxiliary.lean).
  In particular q is unramified and `OddLocal.at_auxiliary` applies.
* At **−q**, r is inert since r ≡ −1 modulo q. The earlier Rankin–Selberg
  count gives r_K(r²m) = r_K(m) exactly.

For every j ≥ 0, replacing m by r^(2j)m therefore preserves the ideal
count exactly, τ modulo 60 and all six base-curve coefficients modulo
their torsion orders. These are identities at every positive index.
The common progression imposes all the residue conditions deliberately.
It gives no implication from equality of ideal counts to equality of Selmer orders.

## Verification and attribution

After the [earlier builds](ODD-SELMER.md#verification-and-sources), build
NodeIndex, NodeDescent, SemistableTwist, GlobalInput, Auxiliary, TauScaling
and CommonScale under `TauTrack.Corners.InertTwists`, one module per capped
Lake invocation. From `tau-track/` run
`lake env lean ../scripts/check-node-twists.lean` under the same cap.
The audit covered 521 declarations in 30 application modules and 1,323 in
21 embedding modules. All 202 public application theorems were also checked
with `#print axioms`. Only propext, Classical.choice and Quot.sound occurred.

The proof uses the workshop, Tau Ceti and Mathlib. The local inputs come from
Tate's algorithm, Silverman (*Advanced Topics*, IV.9), Tau Ceti's
`Affine/Point/Index/TateAlgorithm`, and the workshop's `LocalTamagawa` and
`Corners/BSD99`. The global reduction uses Kolyvagin (1990) and Gross (1991)
through `KolyvaginDeep`. The auxiliary fields use Dirichlet and
`HeegnerBridge`. The coefficient calculations use the Hecke recurrence,
van der Pol's identity (1951), `CauchyDirichlet/Congruence` and the Brandt
congruences in `Precision`. No external Lean source was added.
