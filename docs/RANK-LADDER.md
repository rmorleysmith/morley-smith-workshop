# The rank ladder: parity, amplitudes and depth

Written 16 Dec 2026. This document gathers what the corpus proves about the order of vanishing in twist families,
how it reads in the corners picture (`docs/CORNERS-KEY-FACTS.md`), and the questions it raises at rank 4 and beyond.
Entries: STRUCTURES 1.315, 1.322, 1.323, 1.325, 1.332, 1.333, 1.335.

Status tags are those of CORNERS-KEY-FACTS: `[Lean]`, `[Lean, named hypothesis]`, `[script]`, `[classical]`,
`[reading]`.

## 1. The rule at ranks 0 to 3

**Setting.**
- `f` is a newform of weight 2 and prime level `N`, with sign `+1` and `L(f, 1) ≠ 0`.
- `D < 0` is a fundamental discriminant prime to `N`, and `K = ℚ(√D)`.
- The twist `f ⊗ χ_D` has sign `χ_D(−N)` (Birch's lemma, `twistChiD_fricke`).

**The two bits.**
- The *parity bit* is `π_D = [N splits in K]`. Since `χ_D(−1) = −1`, the sign of the twist is `−1` exactly when `N`
  splits.
- The *amplitude* `t_D` depends on whether `N` is inert or split.
  - `N` inert: `t_D = Σ_i ψ_i e_i(D)`, the amplitude of the Brandt eigenvector `ψ` on Gross's point. Gross's formula
    (`GrossPrime.gross_formula`) reads `√|D|·L(f, 1)·L(f ⊗ χ_D, 1) = 2π²⟨f, f⟩·t_D²/⟨ψ, ψ⟩`.
  - `N` split: `t_D` is the Heegner point `y_D` modulo torsion. Gross–Zagier gives `L′(f ⊗ χ_D, 1)` as a non-zero
    multiple of `ĥ(y_D)`.

**The rule (1.323).** `ord_{s=1} L(f ⊗ χ_D, s) = π_D + 2·[t_D = 0]`.
- The rule was found at 843 Heegner discriminants in six families (11a1, 17a1, 19a1, 37b1, 67a1, 109a1). On the
  inert side it was also seen at 1.315.

| Rung | Example | Status |
|---|---|---|
| 0 (`π = 0`, `t ≠ 0`) | `11a3 ⊗ χ₋₃`, conductor 99, from the hexagonal corner | `[Lean]` weak BSD, 1.332 |
| 1 (`π = 1`, `t ≠ 0`) | the Heegner systems of 11a1, 17a1, 19a1, 37b1; T019 | `[Lean]` Kolyvagin at depth `n`, 1.333 |
| 2 (`π = 0`, `t = 0`) | eight twists of rank two | `[Lean]` weak BSD and `Ш[2] = 0`, 1.322 |
| 3 (`π = 1`, `t = 0`) | `37b1 ⊗ χ₋₁₃₉`, `11a1 ⊗ χ₋₈₂₄`, `11a1 ⊗ χ₋₁₀₀₇`, `17a1 ⊗ χ₋₁₁₃₁` | `[Lean, named hypothesis]` Gross–Zagier, 1.325 |

## 2. Why the steps are 2, and what the next steps might be

**Parity.**
- The root number fixes the order modulo 2.
- When the first amplitude vanishes, the order rises by at least 2:
  - on the inert side, `ord ≥ 2`, since the order is even and `L(f ⊗ χ_D, 1) = 0`;
  - on the split side, `ord ≥ 3`, since the order is odd and `L′ = 0`.
- The rule says the rise is *exactly* 2 in every case computed. That is a fact about the families, not a consequence
  of parity.

**Depth.** `[reading]`, to be checked by the probe lane `probe/rank-beyond-three`.
- Kolyvagin's structure theorem (Kolyvagin, *On the structure of Selmer groups*, Math. Ann. 291 (1991)) bounds the
  Selmer corank of `E` over `K` by the *depth* `ν`. This is the smallest number of Kolyvagin primes for which a
  derived Heegner class is non-zero, `ν = 0` being the Heegner point itself.
  - It assumes that some derived class is non-zero (Kolyvagin's conjecture), which W. Zhang proved under hypotheses
    (Cambridge J. Math. 2 (2014)).
- On the definite side, the level-raised amplitudes of Bertolini–Darmon (Ann. of Math. 162 (2005)) and Howard's
  bipartite Euler systems (J. reine angew. Math. 597 (2006)) play the same part. The quaternion algebras alternate
  between definite and indefinite as primes are added to the level.
- In this reading the rungs are additive: `π`, `π + 2`, `π + 4`, …, each detected one level deeper. The first
  amplitude is depth 0.

**The questions (owner, 16 Dec 2026).** After `0 → 2` and `1 → 3`, are the next jumps `2 → 4` and `3 → 5` (one
rung of depth each), or `3 → 9`, or another pattern?
- The probe lane looks for twists of rank 4 and 5 in the corpus families and in the congruent-number family. There,
  Tunnell's counts are the definite amplitudes (1.285).
- For each such twist it computes the first amplitude, and as many deeper invariants as the families allow.
- One observation bears on `3 → 9`: the orders of `Ш` are squares, and they are squares of amplitudes (§4). A
  multiplicative pattern, if there is one, would be expected first in `Ш` rather than in the rank.

## 3. "Accidental" vanishing: possibly not accidental

In the recap of 16 Dec, the vanishing `t_D = 0` was called an accidental cancellation. The owner's correction is that
it should be treated as possibly not accidental. These are the candidate mechanisms:

1. **Mordell–Weil.** Under BSD, `t_D = 0` exactly when the rank is at least `π_D + 2`. The extra rational points
   would be the cause, and the lattice sum their shadow. `[classical]` as an equivalence under BSD.
2. **One form of weight 3/2.**
   - The `t_D` (inert) and the `y_D` (split) are the coefficients of forms of weight 3/2: Waldspurger (1981),
     Kohnen–Zagier (1981), Gross–Kohnen–Zagier (1987).
   - Bruinier–Ono (Ann. of Math. 172 (2010)) put both sides in one harmonic Maass form.
   - The vanishing of a coefficient is then a property of that one object, not of each lattice sum separately.
     `[classical]`.
3. **A hidden symmetry of Gross's point.** The mirror `σ` (K13), the genus characters of `Pic(O_D)` and the Galois
   action on CM points all act on `e(D)`. The question is whether `ψ ⊥ e(D)` is forced by one of them at the rank-two
   discriminants, in the way that odd modes vanish on doubled cells. `[script]`, to test.
4. **Congruences.**
   - `t_D ≡ 0 (mod ℓ)` goes with `Ш(E^D)[ℓ] ≠ 0`, or with `ℓ` dividing a Tamagawa or torsion factor.
   - `t_D = 0` would be the limit of `t_D ≡ 0` for every `ℓ`.
   - The question is whether the rank-two `D` are visible among those with many small `ℓ | t_D`. `[script]`, to test.

## 4. `Ш` as a squared amplitude: the hexagonal corner at 11

`[Lean]` for the two Gross formulas; `[script]` for the embedding numbers and the orders of `Ш`.

- At `p = 11` there are two classes: `w = 2` (the square corner) and `w = 3` (the hexagonal corner `c`).
- For `D = −3` and `D = −67`, Gross's point lies entirely on `c`. In both cases the embedding orbits are
  `m(D) = (0, 2)` (`scripts/numerics/corners/embeddings/optimal_embeddings.py`).
- The number of embeddings is `m_c·|O_c^×|/|O_D^×|`. That is `2·6/6 = 2` at `D = −3`, where the corner's own
  symmetry cancels, and `2·6/2 = 6` at `D = −67`, where it does not.
- The corpus proves Gross's formula at both, with amplitudes `−2` and `−6`
  (`GrossPrime.gross_formula_11_neg_three`, `GrossPrime.gross_formula_11_m67`). So
  `√67·L(f₁₁ ⊗ χ₋₆₇, 1) = 9·√3·L(f₁₁ ⊗ χ₋₃, 1)`.
- PARI gives `#Ш(11a1 ⊗ χ₋₃) = 1` and `#Ш(11a1 ⊗ χ₋₆₇) = 9`, with Tamagawa product 1 and trivial torsion in both.
- **Reading.** `9 = w_c²`: the CM points of discriminant `−67` sit on the hexagonal corner without its symmetry, and
  the order of `Ш` is the square of the symmetry they do not share.
- **Observation (not a claimed connection).** T019 (1.333) attains Kolyvagin's bound 9 for 37a1 over `ℚ(√−67)`,
  where `#Ш(37a1 ⊗ χ₋₆₇) = 9`.

## 5. Convex hulls

The owner raised the phrase *convex hull* on 16 Dec. These are the places where a convex hull appears in the
picture, each with its status.

1. **The units.**
   - The norm-one elements of `O_i` are its units. Their convex hull in `B ⊗ ℝ` is a regular polygon with `2w_i`
     vertices in a plane: a segment, a square or a hexagon for `w_i = 1, 2, 3`.
   - At `p = 2` it is the 24-cell of the Hurwitz order.
   - The corner weights `½` and `⅓` of the trace formula are the reciprocals `1/w_i` of these polygons' half-orders.
   - `[script]`, to assert.
2. **The Voronoi cells** of the maximal orders (K2) are convex polytopes, and the facet vectors are the relevant
   vectors. `[script]` 1.328.
3. **The Newton polygon.**
   - At `p`, the lower convex hull of the `p`-adic valuations of the coefficients of `x² − a_p x + p` has one slope
     `½` exactly when `E` is supersingular at `p`.
   - The configurations are the supersingular points (Deuring), so they sit where the Newton polygon does not break.
   - `[classical]`.
4. **Equidistribution.**
   - `e(D)/|e(D)|` lies in the simplex of probability measures on the classes. As `|D| → ∞` it tends to the
     equilibrium `(1/w_i)/Σ(1/w_j)`: Duke (1988); Iwaniec (1987) for the coefficients of weight 3/2.
   - The amplitude `t_D` is the displacement of `e(D)` along `ψ`. Vanishing means that `e(D)` lies on the hyperplane
     `ψ^⊥` through the equilibrium.
   - **Terminology.** The *convexity bound* for `L(E^D, 1)` is a different use of the word. It comes from the
     Phragmén–Lindelöf convexity of `log|L|` in `Re s`, not from a convex hull. Through Gross's formula, a
     subconvex bound in `D` is equivalent to `e(D)` approaching the equilibrium faster than the trivial rate (Michel,
     Ann. of Math. 160 (2004); Michel–Venkatesh, Publ. IHÉS 111 (2010)).
   - `[classical]`; the corpus families are `[script]`, to compute.
5. **Mordell–Weil.**
   - `E(ℚ)/tors` with the Néron–Tate height is a lattice of dimension `r`, the rank. Its Voronoi cell is a convex
     polytope of dimension `r` and volume `√Reg`.
   - So the rank is the dimension of a polytope, and the regulator in BSD's leading term is its squared volume. This
     puts BSD's own lattice beside the lattices at `p` (K16).
   - `[classical]`; the cells of the rank-two and rank-three twists are `[script]`, to compute.
6. **Heegner points are collinear.** The `y_D` for varying `D` lie on one line of `E(ℚ) ⊗ ℝ`
   (Gross–Kohnen–Zagier 1987), even when the rank is at least 2. Their convex hull is a segment. `[classical]`.

## 6. Wiring (16 Dec 2026, night)

| Lane | Aim | Kind |
|---|---|---|
| `lane/bsd99` | strong BSD for `11a3 ⊗ χ₋₃`, and `L/Ω` read off the corner amplitude | Lean |
| `lane/rank-ladder` | the rule of §1 as one general Lean theorem, with rungs 0–3 as instances | Lean |
| `lane/amplitude-sha` | `#Ш(E^D)` as a squared amplitude across the inert twists, numerically and in Lean | Lean and numerics |
| `probe/rank-beyond-three` | ranks 4 and 5 in the families, depth, and the causes of §3 | numerics and reading |
| `probe/convex-hulls` | the items of §5 marked "to compute" | numerics |
| Gemini T022 | Eichler's optimal embeddings and Gross's Prop. 6.4 for every `D` | Lean |
