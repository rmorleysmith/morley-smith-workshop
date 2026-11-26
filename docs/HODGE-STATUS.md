# Status: the Hodge thread (26 November 2026, after S46)

Where the workshop stands on the Hodge conjecture after rows S41–S46, what our own machinery can and cannot express,
and the next batch. Grades as in the progress files: `[Lean]`, `[script]`, `[source, P]`, `[source, S]`, `[memory]`,
`[hand]`. Claims by others that are unrefereed are marked *claimed*. Nothing here is a claim of progress on the
conjecture; the workshop builds machinery and maps the ground.

## 1. In one paragraph

Every test-bed we have built is in the region where the Hodge conjecture is a theorem:
- the four curves on `E_i × E_i`, by Lefschetz `(1,1)`;
- `E_i⁴` and S43's Weil family over `ℚ(i)`, where the conjecture is Markman's theorem for abelian fourfolds and the
  family is the discriminant-1 case of Schoen and van Geemen;
- the Fermat quartic surface `X`, its square `X × X` and the Fermat quartic fourfold `Y`, covered by Shioda, Kang and
  Ramón-Marí.

On these, our machinery reproduces the known answer exactly:
- rank equalities (404 = 404, 142 = 142);
- the integral span by four curves;
- the Weil classes and where divisors stop.

It also locates every place a known proof needs a new idea: Weil classes, families, the boundary, dimension 4. We have
not hit a wall because we have not yet walked into the open region. The walls are known and named (§5). The largest gap
*in our own machinery* is that algebraic classes are an input to our Lean statements, not an output: we have no cycle
class map (§4.1).

## 2. The conjecture in November 2026 (sources as checked in S43 and S46)

- **Open in general** (Voisin, guest post, 12 Sep 2026 `[source, P]`).
- **Proved:**
  - divisors (Lefschetz `(1,1)`), hence all varieties of dimension `≤ 3`;
  - **all abelian fourfolds** (Markman, arXiv:2502.03415, Cor. 1.6.1 `[source, P]`); his ICM survey says all abelian
    varieties of dimension `≤ 5` (arXiv:2509.23403 `[source, P]`);
  - Fermat varieties of degree `≤ 20` or prime, and all Fermat threefolds and fourfolds (Shioda; Kang 2016
    `[source, P]`);
  - every Hodge class on an abelian variety is absolutely Hodge (Deligne 1982 `[source, S]`).
- **Frontier:**
  - the smallest open Fermat case is the sixfold `X^6_{44}` (Miranda–Movasati–Rufino–Villaflor, arXiv:2609.27301
    `[source, P]`);
  - general abelian varieties of dimension `≥ 6` (exotic classes beyond the Weil type; Markman's sixfolds cover
    discriminant `−1` only);
  - the variational Hodge conjecture.
- **Claimed, unrefereed:**
  - the rational conjecture for all CM abelian varieties (OpenAI, `openai/math`, Sep–Oct 2026, with a Lean challenge);
    it would cover all our test-beds, and nothing of ours uses it;
  - the integral conjecture for one-cycles fails on a very general ppav of dimension `≥ 4`
    (Engel–de Gaay Fortman–Schreieder, arXiv:2507.15704).

## 3. What our machinery has

| Layer | What exists | Where |
|---|---|---|
| Hodge structures | lattice Hodge structures, polarisations, period domain, Mumford–Tate groups, mixed Hodge structures with Deligne splitting | TauCeti `Geometry/Hodge/` `[Lean]` |
| The conjecture as a statement | `HodgeConjectureFor hs k Alg`, `IntegralHodgeConjectureFor`; the rational form is an equality of ranks (`hodgeConjectureFor_iff_finrank`) | S43 `HodgeConjectureFor.lean` `[Lean]` |
| Instances | `H⁴(X × X)` (404) and `H⁴(Y)` (142), from named geometric inputs | S43 `FermatInstances.lean` `[Lean]` + `[script]` |
| Cycles we can construct | subtori as Plücker vectors; a `J`-stable plane is Hodge; **four curves span `H²(E_i × E_i)` over `ℤ`**; on `E_i⁴` all integral classes in `H₂`, `H₄` | S43 `Subtori.lean`, `HodgeConjectureFor.lean` `[Lean]`; `[script]` |
| Exceptional classes | Weil classes in dimension 2 (= the four curves) and 4 (not products of divisors; `U(H)` against `SU(H)`) | S43 `WeilClasses.lean` `[Lean]`, `weil_classes.py`, S44 `[script]` |
| Characters | Shioda's criterion for Fermat varieties, `d ≤ 24` | S43 `FermatHodgeChars.lean` `[Lean decide]`, `[script]` |
| Bridges | `T(X) = T(E_i × E_{4i})` (Shioda–Inose) | S43 `ShiodaInose.lean` `[Lean]` |
| The ℓ-adic shadow | pole orders 109 / 212 / 404 = cycle counts on `X × X` | S41 `[script]` |
| Modular forms of degree `g` | Siegel modular forms, Fourier expansion, theta series, cusp forms, Φ in every degree, the inverse limit and theta cone, the genus of birth, the Schottky form as a cusp form | `Siegel/`, S46 `[Lean]` |
| The minimal class | `(∑ x_i)^m = m!e_m`; the minimal class on products; the four curves split two and two | S46 `MinimalClass.lean` `[Lean]` |
| Symmetry and critical points | reflection lines of `E*`; the product locus as a reflection locus; odd weight vanishes on `H₁ ∪ H₄`; forced critical points | S45, S46 `[Lean]` |
| Degenerations | limiting mixed Hodge structures of the four curves and of the Weil classes; matroids; Φ blind to the matroid | S46 `[script]`; `Blindness.lean` `[Lean]` |

Outside our build, but in Lean elsewhere (S43 stage 0(a)):
- Paul-Lez/HodgeConjecture states the conjecture with a real cycle class map;
- AxiomMath/MMP has a cycle class map into singular homology;
- TauCeti has Chow groups and singular cohomology with Künneth and cup product.

None of these is connected to our lattice Hodge structures, and the first two are on older Lean versions.

## 4. The gaps in our machinery

1. **No cycle class map.**
   - `Alg` is an argument of `HodgeConjectureFor`, and "cycle classes are Hodge" is a named hypothesis (`hAlgHodge`).
   - The four curves are vectors we chose, proved Hodge, and *identified* with curves by hand.
   - So no Lean statement of ours says "this class is algebraic". For abelian varieties the bridge is reachable:
     abelian subvarieties, graphs of homomorphisms, images and intersections all have explicit classes in
     `Λ^*H¹` (S43 stage 2 did the planes).
2. **Exterior powers and Künneth are not functorial.** Each `H^k` we use is built by hand.
   - S43's open items: Künneth as a functor; `Λ⁴` of the Siegel Hodge structure (the Weil rank 3).
3. **Hodge ring against Lefschetz ring, not formal.** The precise form of "where divisors stop":
   - the Hodge classes are the invariants of the Hodge (Mumford–Tate) group;
   - the classes generated by divisors are the invariants of the Lefschetz group (Murty, Milne `[source, S]`);
   - S44 found the gap on the Weil family as `U(H)` against `SU(H)` `[script]`.

   TauCeti has the Mumford–Tate group, but the comparison is not in Lean.
4. **Families are scripts only.**
   - That Weil classes stay Hodge along the whole family is `[script]` (S43 stage 6).
   - Deligne's Principle B and the variational Hodge conjecture are statements in prose.
5. **Degenerations are scripts only.** Weight filtrations of `N`, limiting mixed Hodge structures and the fixed part
   are computed exactly but not formalised. TauCeti's mixed Hodge structures are a base to build on.
6. **The Schottky thread has three loose ends:**
   - `J⁽³⁾ = 0` is a named hypothesis (Witt, Igusa–Kneser);
   - agreement of the general Φ with the old degree-two `siegelPhi` (reindexing of forms);
   - a formula for `J`'s coefficients from `Δ`'s (why the ratios `1, −1, 2, 6, −12, 40`).
7. **Nothing beyond dimension 4.** No test-bed reaches the open region (abelian sixfolds; `X^6_{44}`).

## 5. The walls (mathematical, not ours), and where each shows on our objects

| Wall | What it is | Where we see it |
|---|---|---|
| **Constructing cycles off CM points** | at CM points the symmetries give cycles (graphs); moving in moduli, the class stays Hodge but the cycle must be rebuilt | the four-curve products on `E_i⁴` do not deform along the Weil family (S43 stage 6); on a Weil-type Jacobian curve-built classes give `θ` only (S44) |
| **The variational Hodge conjecture** | algebraic classes deform along Hodge loci (open); absolutely Hodge classes do (Principle B, a theorem) | the Weil class is algebraic at `E_i⁴` and Hodge on the family; VHC alone would finish it, Markman's sheaves do it |
| **Absolutely Hodge is not algebraic** | Deligne's theorem stops at absolute Hodge | exactly on the Weil classes (S43 stage 9) |
| **Integrality** | the integral conjecture fails in general | claimed for the minimal class in dimension `≥ 4`, found at the toroidal boundary with `M(K₅)`; Φ cannot see it (S46) |
| **Reaching the open region** | dimension `≥ 6` abelian; `X^6_{44}` | none of our objects |

## 6. The next batch (proposals; see the chat of 26 Nov 2026 for the discussion)

- **A. Cycles in Lean (recommended core, S47).** A lattice-level cycle class map for abelian varieties: classes of
  abelian subvarieties in any dimension, graphs of homomorphisms, images under isogenies, intersection as cup product.
  Prove that they are Hodge, removing `hAlgHodge` for these cycles. Then the Lefschetz-against-Hodge criterion, with
  the Weil family as the first case where they differ, in Lean. Also: `Λ^k` and Künneth as functors; Weil classes
  Hodge on the whole family (a Lean form of Principle B's input). This closes gaps 1–4.
- **B. Degenerations in Lean.** The weight filtration of `N` with `N² = 0`, the induced filtration on `Λ^k`, the limiting
  mixed Hodge structure on TauCeti's base; S46's 6(a) and 7(b) as theorems. Closes gap 5.
- **C. The frontier atlas.** Scripts and sources, no Lean.
  - Abelian sixfolds: Mumford–Tate types whose Hodge ring is bigger than the Lefschetz ring; which are covered by
    Markman and which are open.
  - The Fermat sixfold `X^6_{44}`: which Hodge characters no known construction reaches.

  This puts our machinery on the open ground, as a map.
- **D. The Schottky thread.** `J⁽³⁾ = 0` (via `dim S₈(Γ₃) = 0` or Siegel–Weil); the Ikeda coefficient formula; the 691
  congruence against its source. Closes gap 6.
