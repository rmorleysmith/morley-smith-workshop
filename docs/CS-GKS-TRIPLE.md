# Construction sheet: a cycle for the first forced zero, `H³(E_i × E_ρ²)` over ℚ

1 Dec 2026. S68, step C2 (`docs/S68-BEILINSON-BLOCH.md` §5). This sheet comes after the mixed sign law
was derived (`Zeta12/MixedSignLocal.lean`, 8fd5633). Purpose: say what the cycle is, what the libraries
have, and what would have to be brought up to speed.

## Objects

- `E_i : y² = x³ − x` (32a2) and `E_ρ : y² + y = x³` (27a3). Over ℚ both have rank 0 (Lean:
  `finrank_point_curve32a`, S52 `Rank27`).
- `X = E_i × E_ρ × E_ρ`. The forced zero is the mixed piece `(j,l) = (1,2)`:
  `M = f_{ψ_i} ⊗ f_{ψ_ρ²} ⊂ H¹(E_i) ⊗ Sym²H¹(E_ρ) ⊂ H³(X)`, with `w(M) = −1`
  (`forcedZeros_triple`, derived in `rootNumberLocal_eq_bbSignMixed`). Numerically `L′(M, 2) ≈ 5.6857`.
- Triple-product factorisation. For a CM curve, `Sym²H¹(E_ρ) = Ind ψ_ρ² ⊕ χ₋₃(−1)`, so
  `H¹(E_i) ⊗ H¹(E_ρ) ⊗ H¹(E_ρ) = M ⊕ (E_i ⊗ χ₋₃)(−1) ⊕ E_i(−1)` and

  `L(E_i ⊗ E_ρ ⊗ E_ρ, s) = L(M, s) · L(E_i ⊗ χ₋₃, s − 1) · L(E_i, s − 1)`.

  The two other factors are the curves `y² = x³ − 9x` (288) and 32a2 at their centres. Both have
  rank 0 in Lean (`Rank288`, `Rank32`), and root number `+1`. So the global triple-product sign is
  `−1`, carried entirely by `M`, and `L′(triple, 2) = L′(M, 2) · L(288, 1) · L(32a2, 1)`.
- **The cycle: Gross–Kudla–Schoen.** The local triple-product signs at 2 and 3 are `+1`: at 2 the
  `E_ρ` components are unramified principal series, and at 3 the `E_i` component is. In each case
  Prasad's dichotomy (1990) gives `+1` when one of the three representations is a principal series.
  So the set of places with local sign `−1` is `{∞}`, and Gross–Kudla place the cycle on a product
  of modular curves.

  Construction: take `C = X₀(864)`, `864 = lcm(32, 27)`, with base point the cusp `∞`, and the
  modular parametrisations `φ_i : C → E_i`, `φ_ρ : C → E_ρ`. The modified diagonal is

  `Δ_GKS = Δ₁₂₃ − Δ₁₂ − Δ₁₃ − Δ₂₃ + Δ₁ + Δ₂ + Δ₃ ∈ Z₁(C³)`,

  where `Δ₁₂ = {(x, x, ∞)}` and `Δ₁ = {(x, ∞, ∞)}`. The cycle on `X` is
  `Z = (φ_i × φ_ρ × φ_ρ)_* Δ_GKS ∈ CH²(X)`, projected to the `M`-isotypic part.
- **The expectations, as theorems of others:**
  - `Δ_GKS` is homologically trivial (Gross–Schoen 1995).
  - Its height is `L′(1/2)` times local factors: Gross–Kudla (1992) formulated this, and
    Yuan–Zhang–Zhang proved it ("Triple product L-series and Gross–Kudla–Schoen cycles"). So
    `L′(M, 2) ≠ 0` would make `Z` non-torsion modulo rational equivalence.

## The Picard test: `C₀ : y³ = x⁴ + 1` (done 1 Dec 2026)

`scripts/numerics/zeta12_picard_curve.py` (exact point counts, every prime `5 ≤ p < 200`) shows that
`Jac(C₀)`, with `C₀ : y³ = x⁴ + 1`, is a twist of `E_ρ` (`y² = x³ − 1`) times a surface with the traces
of two copies of a quartic twist of `E_i`. Geometrically, `Jac(C₀) ~ E_ρ × E_i²`.

`C₀` is the case `t = 0` of Laga–Shnidman's bielliptic Picard family `C_t : y³ = x⁴ + 2tx² + 1`
(arXiv:2312.12965). They prove:

- `κ(C_t)` is torsion in `CH₁(J_t)` exactly when `Q_t` is torsion, where `Q_t = (4(t² − 1), 8t(t² − 1))`
  lies on `E_t : y² = x³ + 64(t² − 1)²` (Thm 1.1, Cor 1.2).
- `h³(J_t)^{μ₆} ≅ h¹(E_t)(−1)`.

The point and curve are in the form of their general `(a, b)` formula, which we checked by algebra. At
`t = 0`, `Q₀ = (−4, 0)` is 2-torsion, so `κ(C₀)` is torsion.

**What we did with our own machinery.**

1. **Symmetry kills the class.**
   - `σ(x, y) = (ix, ρy)` acts on `x^m dx/y^n` by `i^{m+1}ρ^{−n}`. So `H¹(C₀) ⊗ ℂ` is the sum of the
     six characters `(a, b) ∈ ℤ/4 × ℤ/3` with `a, b ≠ 0`.
   - In `∧³H¹ = H³(Jac)` no triple of distinct characters sums to zero, so `(∧³H¹)^{μ₁₂} = 0`.
   - Under the family symmetry `μ₆ = ⟨σ²⟩` exactly two triples survive, `{(1,b), (2,b), (3,b)}`
     for `b = 1, 2`. These are the lines `det V_b`, of Hodge types `(2,1)` and `(1,2)`, and `σ`
     acts on them by `i⁶ = −1`.
   - `H¹` has no invariants, so the counts hold for `H³_prim` too.
   - The full cube `H¹^{⊗3}` has 12 invariant monomials: the vanishing is a property of the
     alternating cube.
   - Laga–Shnidman's criterion (*Vanishing criteria for Ceresa cycles*, Compositio 2025) says that
     `H³_prim(J)^{Aut} = 0` makes the Ceresa class vanish in `CH ⊗ ℚ`. With it, the first count
     gives torsion at `t = 0`.
   - Lean: `Zeta12/PicardInvariants.lean` (`invUnder_one`, `invUnder_two`, `hodge_invUnder_two`,
     `sum_invUnder_two`, `h1_invUnder_two`, `card_tensor_invariants`, `sigma_preserves`,
     `tau_preserves`).
2. **The `μ₆` piece is `h¹(36a1)(−1)`, checked exactly.**
   - For `p ≡ 1 (mod 3)`, `det(Frob | V_b)` comes in `ℤ[ρ]` from character sums over `𝔽_p, 𝔽_{p²},
     𝔽_{p³}` and Newton's identities. It satisfies `det V₁ + det V₂ = p · a_p(y² = x³ + 1)`, with
     `det V₁ = p·π`, `N(π) = p`, for every prime `p < 110`.
   - For `p ≡ 2 (mod 3)` Frobenius swaps `V₁, V₂` and `a_p = 0`.
   - 36a1 has root number `+1`, rank 0 (2-descent) and torsion `ℤ/6`, all exact in PARI. So **no
     zero is forced in the piece the Ceresa class sees**, matching the torsion theorem.
   - Script: `scripts/numerics/zeta12_picard_ceresa.py`.
3. **The family, the same identification for `t = 2, …, 5`** (exact Frobenius check at
   `p ≡ 1 mod 3`, `p < 62`):

   | `t` | `E_t` | root number | rank | `Q_t` |
   |---|---|---|---|---|
   | 2 | `y² = x³ + 576` | `−1` | 1 | infinite order |
   | 3 | `y² = x³ + 4096 ≅ x³ + 1` | `+1` | 0 | order 6 |
   | 4 | `y² = x³ + 14400` | `+1` | 2 | infinite order |
   | 5 | `y² = x³ + 36864` | `−1` | 1 | infinite order |

   The sign forces a zero at `t = 2, 5`, and there `κ(C_t)` has infinite order. At `t = 4` the sign
   is `+1` yet the rank is 2 and `κ` has infinite order. **Signs detect zeros of odd order only**: a
   framework built on root numbers predicts cycles where the sign is `−1` and is silent at even
   order. This is the standard limitation, now seen in our own family.

**Conclusion of the test.** The framework, meaning our symmetry counts plus the local-sign
machinery, agrees with the proved theorem at every point we checked. The one classical input is
Laga–Shnidman's criterion turning `(∧³H¹)^{Aut} = 0` into torsion, a statement about Chow motives
with group actions.

Related, for orientation:
- Qiu–Zhang (Tunisian J. Math. 2024): vanishing of the Gross–Schoen cycle from invariant counts of
  the same kind.
- Lilienfeldt–Shnidman, "Experiments with Ceresa classes of cyclic Fermat quotients": a
  computational study consistent with Beilinson–Bloch.
- Bloch (Crelle 350, 1984): the Ceresa cycle of the Fermat quartic, where Beilinson–Bloch began.

## C2d: the cyclic quotients of `F₁₂` (done 1 Dec 2026)

Which curves can carry a cycle for `M`? A cycle canonically attached to a curve sees only the part of
`∧³H¹` that is invariant under the automorphisms. For a curve `y¹² = xᵃ(1 − x)ᵇ` with a base point
fixed by `μ₁₂`, that part is spanned by the triples of characters `{u₁, u₂, u₃}` with
`u₁ + u₂ + u₃ ≡ 0 (mod 12)`. Each triple carries the Hecke character `∏ −J(χ^{uᵢa}, χ^{uᵢb})` of
`ℚ(ζ₁₂)`, whose infinity type is its vector of Hodge counts over the four embeddings. `M` has the
Galois orbit of `(3, 1, 2, 0)`.

- **The six curves.** Up to isomorphism there are six curves `C^12_{a,b}` (Lean `classification`):
  `(1,1)` (genus 5, hyperelliptic), `(1,2)` (genus 4), `(1,3)` (the Picard curve), `(1,4)` (genus 4),
  `(1,5)` (genus 3) and `(1,11)` (genus 0).
- **Only `(1,2)` has `M`'s infinity type.** Its invariant triples are exactly one Galois orbit of
  four, `{1,2,9}, {2,3,7}, {3,10,11}, {5,9,10}`, all of `M`'s infinity type, and no other curve has
  one (Lean `inv3_one_two`, `hlist_one_two`, `no_other_M_type`).
  - Geometrically `Jac(C^12_{1,2}) ~ E_i × E_ρ × A` with `A ~ E_ρ²`: `u = 3, 9` give `E_i`,
    `u = 2, 10` give `E_ρ`, and `u = 1, 5, 7, 11` (CM type `{1, 7}`) give `A`. The triple
    `{1, 2, 9}` takes one character from each.
  - So the invariant part lies in `H¹(A) ⊗ H¹(E_ρ) ⊗ H¹(E_i)`: three factors, as a triple product
    must have.
  - The quotient maps `y ↦ y³` and `y ↦ y²` are `C → (y⁴ = x(1 − x)²)` (genus 1, CM by `ℚ(i)`) and
    `C → (y⁶ = x(1 − x)²)` (genus 1, CM by `ℚ(ρ)`).
- **The `(1,2)` piece is a relative of `M`, not `M`.** Its Frobenius traces at `p ≡ 1 (mod 12)`
  differ from `a_p(32a2)(a_p(27a3)² − 2p)` (at `p = 13`: `−88` against `−6`). They match no product
  of quartic and sextic twists of `E_i`, `E_ρ` either. The factor from `A` is a `ψ_ρ`-type character
  of `ℚ(ζ₁₂)` twisted by a finite character that does not descend. No cyclic quotient of `F₁₂`
  carries `M` itself. The same holds for `F₂₄` and `F₃₆`: their only orbits of `M`'s infinity type
  are `P` pulled back (`zeta12_fermat_quotients_n.py`).
- **Its sign is `−1`.**
  - PARI identifies the Hecke character of the piece (`gcharidentify` from 40 primes, checked on 46
    more). Its conductor is `𝔭₂²𝔭₃` (norm 144).
  - The functional equation holds to `2⁻¹³¹` with **root number `−1`**, `L(P, 2) = 0` and
    `L′ ≈ 2.630` (unitary normalisation, centre `1/2`).
  - These are floating-point values, printed by `zeta12_fermat_quotients.py --signs` and not
    asserted.
  - Cross-check: the same pipeline gives `L(1/2) = 0.7239`, conductor norm 4, sign `+1` for a piece
    on `C^12_{1,1}`. That matches Lilienfeldt–Shnidman's `L(M^{12}, 2) ≈ 0.724` (Prop. 4.2).
- **Automorphisms.**
  - No permutation of `(1, 2, 9)` is a unit multiple of it, so no Möbius map of the branch points
    lifts.
  - The branching signature is `(12, 6, 4)`. If, as I recall Singerman's 1972 list, the triangle
    group `(4, 6, 12)` is maximal, then `Aut(C^12_{1,2}) = μ₁₂`. The list has not been checked
    against the source.
  - Granting that, the piece is the whole of `(∧³H¹)^{Aut}`, and the Gross–Kudla–Schoen cycle at
    `e = (0, 0)` is the canonical cycle there. Beilinson–Bloch then predicts a non-torsion class in
    the `P`-part of `CH²`.
  - That this class is the Gross–Kudla–Schoen cycle itself is the natural expectation. It is not
    implied by Beilinson–Bloch alone.
- **The other pieces.**
  - `C^12_{1,1}` has a mirror-type orbit (sign `+1`) but is hyperelliptic, so its cycle is torsion
    anyway.
  - `C^12_{1,4}` has a `ψ_ρ³`-type pair `{1,4,7}, {5,8,11}`, a relative of Schoen's `η(3z)⁸`. Its
    base change to `ℚ(ζ₁₂)` has sign `−1`, so exactly one of the two descents to `ℚ` carries a
    forced zero. Two things are open: which descent is the piece, and how the extra automorphism
    (unit 7 swapping `0` and `∞`) acts on it.

## C3: the harmonic volume of `C₁₂ : y¹² = x(1 − x)²` (done 1 Dec 2026)

The question is whether the Gross–Kudla–Schoen (equivalently, Ceresa) cycle of `C₁₂` has a non-torsion
image in the intermediate Jacobian of `P`. That would make it non-torsion **modulo algebraic
equivalence**: `P` is irreducible with a `(3,0)` part, because its four Hodge lines have distinct
weights and form one Galois orbit, so algebraically trivial cycles map to `0` in `J(P)`.

**The reduction.**
- Take the base point over `x = 0` (fixed by `μ₁₂`) and the holomorphic eigenforms
  `η_u = x^{⟨u/12⟩−1}(1 − x)^{⟨2u/12⟩−1} dx` for `u ∈ {1, 2, 3, 7}`.
- Let `κ` be a lift of `[0, 1]` on sheet `0` followed by the lift on sheet `2` backwards. Sheets `0`
  and `2` meet over `x = 1`. The `σ^k κ` generate `H₁` (they span the cycles of the dessin).
- For holomorphic `u, v`, the iterated integral `∫ η_u η_v` is a homomorphism `π₁ → ℂ/(periods)`
  (Chen) that multiplies by `ζ^{u+v}` under `σ`. If `w = −(u + v)` is a new character of `H¹`, it is
  the coordinate of the cycle on the triple `{u, v, w}` (Harris–Pulte; Darmon–Rotger–Sols). If `w`
  is not a character, its value is forced into `ℚ(ζ₁₂)`.
- By Chen's formulas everything is decided by one real number:
  `R_{uv} = ∫∫_{0<s<t<1} f_u(s) f_v(t) / (B_u B_v)`.
  - Here `f_u` is the integrand of `η_u` on `[0, 1]` and `B_u = ∫₀¹ f_u` is a Beta value.
  - The numerator is Tadokoro's `₃F₂(1)`.
- If `R_{uv} ∉ ℚ(√3)` for a `P` pair, the cycle is non-torsion modulo algebraic equivalence. This
  has the shape of Otsubo's criterion for the Fermat curves themselves.
- Lean (`HarmonicPalindrome`): the pairs are `{1,2}` (type `(2,1)`) and `{2,3}, {2,7}, {3,7}` (type
  `(3,0)`). The forced pairs are `{1,3}, {1,7}`. The Picard curve has no `P` pair.

**The numbers** (`zeta12_harmonic_volume.py`, 60–80 digits, printed and not asserted).

| Curve | Pairs | `R` | Over `ℚ(ζ_N)⁺` |
|---|---|---|---|
| `C₁₂`, forced | `{1,3}`, `{1,7}` | `1/√3`, `(3 + √3)/6` | in, as forced |
| `C₁₂`, `(3,0)` | `{2,3}`, `{2,7}`, `{3,7}` | `0.52929…`, `0.82150…`, `0.83487…` | none with coefficients ≤ 10¹⁵ |
| `C₁₂`, `(2,1)` | `{1,2}` | `0.55251…` | none with coefficients ≤ 10¹⁵ |
| `C^12_{1,1}` (hyperelliptic) | all ten | `1/2` | in: the palindrome |
| Picard `C^12_{1,3}` | forced, and the repeat `{2,5,5}` | `1/√3`, `(3 + √3)/6` | in (Laga–Shnidman: torsion) |
| Klein quartic `C^7_{1,2}` | `{1,2}`, `{1,4}`, `{2,4}` | `0.549…`, `0.831…`, `0.854…` | none (Kimura: non-torsion) |
| `C^12_{1,4}` (Schoen's `ψ_ρ³` type) | `{1,4}`, `{1,7}`, `{4,7}` | `0.775…`, `0.838…`, `0.604…` | none; its three forced pairs are in |

- **Symmetry check.** The three `(3,0)` pairs of `C₁₂` must compute one coordinate, since the cycle
  is symmetric. They do:
  - `R₃₇ = (1 + 1/√3) R₂₃`;
  - `(2 + 2√3) R₂₇ + (2 + √3) R₂₃ = 3 + 2√3`.
  - Both are PSLQ relations, with residuals at the working precision. Read exactly, they are `₃F₂`
    identities of contiguous or Thomae type.
- The `(2,1)` value `R₁₂` has no such relation to `R₂₃`: it is the other coordinate.

**Conclusion (numerical).** The `P`-coordinates of the cycle of `C₁₂` are not in `ℚ(ζ₁₂)` to 80
digits with coefficients up to `10¹⁵`. This is evidence that the Gross–Kudla–Schoen and Ceresa
cycles of `C₁₂` are non-torsion modulo algebraic equivalence. It is the cycle that Beilinson–Bloch
asks for at the sign `−1` of `P`. It is not a proof:
- irrationality of a `₃F₂(1)` ratio is out of reach;
- a rigorous version of the weaker statement "non-trivial modulo algebraic equivalence" would bound
  the distance from the lattice with interval arithmetic.

Published results that do not reach this curve:
- Nemoto (2024) needs a prime `p > 7` dividing `N`.
- Otsubo (2012) treats `F_N` itself.
- Kimura and Tadokoro treat the Klein quartic and `F₆`.

`C^12_{1,4}` behaves the same way.

**The palindrome.**
- **The area picture.** Write `X(t) = ∫₀ᵗ f_u` and `Y(t) = ∫₀ᵗ f_v`. Then `R_{uv} − 1/2` is the signed
  area between the path `t ↦ (X, Y)` and the diagonal of the rectangle `[0, B_u] × [0, B_v]` (the
  Lévy area), divided by `B_u B_v`.
- **Reading backwards.** Reading the path backwards swaps the order of the two forms (`iter_reverse`).
  The two orders add up to the product (`shuffle`).
- **Torsion from symmetry.** When the Möbius map `x ↦ 1 − x` lifts, as on the hyperelliptic
  `C^12_{1,1}`, every path is symmetric under the half-turn of its rectangle. Its area is then zero and
  `R = 1/2` (`iter_palindrome`). This is the hyperelliptic reason the cycle is torsion, seen in one
  line.
- **Where symmetry fails.** On `C₁₂` no Möbius map lifts (`no_moebius_one_two`): the palindrome is
  broken, and the broken part is the cycle.
- **Hopf-algebra reading.** Iterated integrals form the shuffle Hopf algebra, whose antipode reverses
  words, `S(uv) = vu`. The coordinate of the cycle is the non-palindromic part `uv − vu`, the first Lie
  bracket of the path signature.

**The twelve-tone reading.**
- Characters are pitch classes. `H¹(C₁₂)` misses `{0, 4, 6, 8}`, and the holomorphic set is
  `{1, 2, 3, 7}`.
- The invariant triples are the trichords that sum to `0 mod 12`: `{1,2,9}`, `{2,3,7}`, `{3,10,11}`,
  `{5,9,10}`. All four are the set class `(015)`. The Galois group `(ℤ/12)^×` acts as the identity,
  `M₅`, `M₇` and inversion.
- The pair-plus-note splittings of `{2,3,7}` are the three readings `(2,3 | 7)`, `(2,7 | 3)`,
  `(3,7 | 2)`. They give one coordinate, which is the symmetry relation above.
- The interval cycles `(1,7,4)` and `(1,4,7)` of `{1,2,9}` and its inversion are retrogrades of each
  other. On this curve, retrograde is not prime: `R₂₃ ≠ R₃₂ = 1 − R₂₃`.

**The ribbon reading.**
- The loop `κ` goes out along one sheet ("one oscillation"). At `x = 1` it turns round the branch
  point, where sheets `0` and `2` meet with local monodromy `ζ²` (the twist). It then comes back along
  the other sheet ("another oscillation").
- The phases `1 − ζ^{2u}` in the periods and `1 − ζ^{2(u+v)}` in the iterated integral record the
  twist.
- These are readings, not claims. The precise statement is the antipode/palindrome mechanism above.

## The cycle in Lean (C2a, done 1 Dec 2026)

- **`Zeta12/GKSCycle.lean`** works on TauCeti's Chow groups. Setting: `C` separated, quasi-compact,
  locally of finite type over a field `k`, with a `k`-point `e`.
  - `C³ = C ×_k (C ×_k C)` as Mathlib pullbacks; the seven maps `d₁₂₃, …, d₃` as `pullback.lift`s;
    `gks α` for any `n`-cycle `α` (for a curve, `α = [C]`), built with `Chow.cyclesMap`.
  - Proved: every projection `C³ → C` and `C³ → C²` sends `Δ_GKS` to zero **as a cycle**
    (`cyclesMap_pr₁_gks`, …, `cyclesMap_pr₂₃_gks`), because maps through `Spec k` kill `n`-cycles
    for `n ≠ 0` (`cyclesOfDimension_spec_eq_bot`).
- **`Zeta12/GKSKunneth.lean`** handles the remaining `H¹ ⊗ H¹ ⊗ H¹` component, which needs a cycle
  class map, in a Künneth model.
  - The class of a cycle pairs with `a ⊗ b ⊗ c` by `∫` of the pulled-back classes, so `Δ_GKS` gives
    `∫(a − a(e))(b − b(e))(c − c(e))` (`gksPairing_eq`). This vanishes because `H^{≥3}` of a curve is
    zero (`gksPairing_eq_zero`): Gross–Schoen's homological triviality.
  - Witness at every genus: `curveModel ω`, the ring `K ⊕ V ⊕ K` with cup product `ω`
    (`curveModel_gksPairing_eq_zero`, `curveModel_integral_mul`).

## Ledger: what is ours, what is classical input, and where it could come from

| Step | Status | Source |
|---|---|---|
| Sign of `M` (`w = −1`) | Lean, from local constants | ours (`MixedSignLocal`); GL₂ local-constant properties are input |
| Symmetry counts on `∧³H¹` | Lean | ours (`PicardInvariants`), the same style as S42 `FermatQuarticChars` |
| Frobenius on the `μ₆` piece | exact script | ours |
| Invariants vanish ⇒ cycle torsion | classical input | Laga–Shnidman (2025), Qiu–Zhang (2024); needs Chow motives with group action, not in any library |
| `Δ_GKS` as a cycle, projections kill it | Lean | TauCeti `Chow.cyclesMap`, Mathlib pullbacks |
| Class of `Δ_GKS` vanishes | Lean in the Künneth model | ours; the cycle class map itself is absent from the libraries |
| Curve with maps to `E_i`, `E_ρ` | `M`: not on any cyclic quotient of `F₁₂` (Lean + exact traces) | `X₀(864)` needs modular parametrisations (absent) |
| Relative `P` of `M` on `y¹² = x(1 − x)²` | invariant count in Lean; sign `−1` by PARI | ours; `Aut = μ₁₂` rests on the maximality of the triangle group `(4,6,12)` |
| Height of `Z` = `L′(M, 2)` × local factors | classical input | Gross–Kudla, Yuan–Zhang–Zhang |
| `L′(M, 2) ≠ 0` | float only (`5.6857`) | rigorous by interval arithmetic: C2c |

## What the libraries have (listed 1 Dec 2026: `ls -R` of `TauCeti/AlgebraicGeometry/{Chow,AlgebraicCycle,IntersectionNumber,ModularCurve,AbelianVariety}`, `mathlib/Mathlib/AlgebraicGeometry/AlgebraicCycle`; grep of both trees for the names below; octo, scope `everything`)

| Needed | Status |
|---|---|
| Algebraic cycles, `div`, pushforward along quasi-compact maps | Mathlib `AlgebraicCycle`; TauCeti `AlgebraicCycle/Basic` |
| Chow groups `CH_k`, rational equivalence, functorial pushforward over a field, degree | TauCeti `Chow/Basic`, `Chow/Pushforward` |
| Closed immersions transport cycles; diagonals | TauCeti `AlgebraicCycle/Basic`; Mathlib diagonal |
| Intersection numbers on surfaces, numerical equivalence | TauCeti `Chow/SurfaceIntersection`, `IntersectionNumber` |
| Exterior product of cycles, flat pullback, intersection in dimension ≥ 3 | **absent** (only open-immersion restriction) |
| Cycle class map, homological equivalence, Künneth in a Weil cohomology | **absent** |
| Abel–Jacobi map, intermediate Jacobian, ℓ-adic Abel–Jacobi | **absent** |
| Heights of cycles (Beilinson–Bloch, Gillet–Soulé) | **absent** (TauCeti has heights of points: `Height/`, `TateLimit`) |
| `X₀(N)` as a curve and modular parametrisations `X₀(N) → E` | **absent** (TauCeti `ModularCurve` has moduli problems, no parametrisation) |
| Local constants of `GL₂`, triple-product signs (Prasad) | **absent** (TauCeti has character conductors, Gauss sums of Grössencharacters) |

## What would need bringing up to speed

1. **Not near-term in Lean: non-triviality of `Z`.** It needs either heights of cycles or an
   Abel–Jacobi map, and both are research-scale library projects. The realistic route keeps
   Yuan–Zhang–Zhang as a named input and certifies the two analytic facts outside Lean:
   - `L′(M, 2) ≠ 0`, by interval arithmetic on the series (we have `5.6857` as a float);
   - `L(288, 1) ≠ 0` and `L(32a2, 1) ≠ 0`, exactly by modular symbols (the eigenform-testing route).
2. **The curve.** The construction uses `X₀(864)` and its parametrisations, which nobody has in Lean.
   Alternative curves with maps to both `E_i` and `E_ρ` avoid modular curves:
   - Fermat curves `F₁₂ → F₃, F₄`;
   - Picard-type curves.

   The Picard test shows the constraint: a cycle canonically attached to the curve and its base
   point is invariant under the automorphisms fixing `e`. So its `M`-component can be non-zero only
   if `M` meets the invariants. A candidate curve must be chosen so that it does (an invariant
   count of the `PicardInvariants` kind), and the height formula of Yuan–Zhang–Zhang does not apply
   to it as stated.

## Recommendation (not agreed)

- ~~**C2a**~~ (done: `GKSCycle`, `GKSKunneth`).
- ~~**C2b**~~ (done: the Picard test passes; see the section above).
- **C2c:** rigorous `L′(M, 2) ≠ 0` by interval arithmetic, with Yuan–Zhang–Zhang as the named input.
- ~~**C2d**~~ (done: only `y¹² = x(1 − x)²` has `M`'s infinity type, as a twisted relative with
  sign `−1`; see the section above and `docs/S68-WAY-FORWARD.md`).
- **C2e (new, small):** rank 0 of 36a1 (`y² = x³ + 1`) in Lean by our 2-descent (the `Rank288`
  pattern), so that both sides of the Picard test are formal apart from the Laga–Shnidman criterion.

## Sources
- N. Otsubo, *On the Abel–Jacobi maps of Fermat Jacobians*, Math. Z. 270 (2012), arXiv:1003.0357
  (first part read 1 Dec 2026): Thm 1.1, `₃F₂(1)` criterion for `F_N`.
- Y. Tadokoro, *A nontrivial algebraic cycle in the Jacobian variety of the Fermat sextic*,
  arXiv:0710.5209 (read 1 Dec 2026): Prop. 3.7 (the `₃F₂` for iterated integrals), Thm 2.2.
- Y. Nemoto, *Non-torsion algebraic cycles on the Jacobians of Fermat quotients*, Canad. Math. Bull.
  (2024), arXiv:2404.11873 (first part read 1 Dec 2026): Thm 1.1 needs a prime `p > 7` dividing `N`.
- P. Eskandari, V. K. Murty, *On the harmonic volume of Fermat curves*, Proc. AMS 149 (2021) (abstract
  only).
- H. Darmon, V. Rotger, I. Sols, *Iterated integrals, diagonal cycles and rational points on elliptic
  curves* (2012) (recalled, not re-read): the Abel–Jacobi image of `Δ_GKS` as an iterated integral.

- J. Laga, A. Shnidman, *Ceresa cycles of bielliptic Picard curves*, arXiv:2312.12965 (read 1 Dec
  2026: abstract and §1 verbatim; later sections from a summary only).
- J. Laga, A. Shnidman, *Vanishing criteria for Ceresa cycles*, Compositio Math. 161 (2025),
  arXiv:2406.03891 (abstract read).
- C. Qiu, W. Zhang, *Vanishing results in Chow groups for the modified diagonal cycles*, Tunis. J. Math.
  6 (2024), arXiv:2209.09736.
- A. Beauville, C. Schoen, *A non-hyperelliptic curve with torsion Ceresa cycle modulo algebraic
  equivalence*, arXiv:2106.08390.
- D. Lilienfeldt, A. Shnidman, *Experiments with Ceresa classes of cyclic Fermat quotients*,
  arXiv:2112.00520.
- S. Bloch, *Algebraic cycles and values of L-functions*, J. reine angew. Math. 350 (1984), 94–108.
- B. Gross, S. Kudla, Compositio 81 (1992); B. Gross, C. Schoen, Ann. Inst. Fourier 45 (1995);
  X. Yuan, S. Zhang, W. Zhang (preprint); D. Prasad, Compositio 75 (1990).
- D. Lilienfeldt, A. Shnidman, *Experiments with Ceresa classes of cyclic Fermat quotients*,
  arXiv:2112.00520 v2 (read in full 1 Dec 2026): Beauville's eigenvalue criterion; the curves
  `C^9_{1,2}`, `C^12_{1,3}`, `C^15_{1,5}`; Jacobi-sum characters identified in Magma; `L(M^{12}, 2) ≈ 0.724`.
- D. Singerman, *Finitely maximal Fuchsian groups*, J. London Math. Soc. (2) 6 (1972) (recalled, not
  re-read).
- *Non-vanishing of Ceresa and Gross–Kudla–Schoen cycles associated to modular curves*,
  arXiv:2407.20998 (not yet read).
