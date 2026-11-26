# Status: the Hodge thread (26 November 2026, after S47)

Where the workshop stands on the Hodge conjecture after rows S41–S47, what our own machinery can and cannot express,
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
not hit a wall because we have not yet walked into the open region. The walls are known and named (§5). S47
walked the linear side of the machinery up to them and mapped them in our coordinates (`docs/S47-LIMITS.md`). The largest gap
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
| **Cycles of abelian varieties (S47)** | Hodge classes of a complex torus in every dimension, as fixed points of the Deligne circle; cup products; subtorus classes (Plücker vectors), images, graphs, Pontryagin products; **`AbCycles ⊆ Hodge`**; the divisor algebra `⊆ Hodge` (Riemann condition); `γ^{g−1} = (g−1)!·[Θ]` on `E_i^g` | S47 `DeligneCircle`, `Subvarieties`, `MinimalClassHomology`, `Divisors` `[Lean]` |
| **Lefschetz against Hodge (S47)** | divisor algebra = Lefschetz invariants on nine test-beds, the exceptional classes being the Weil classes; **the Weil classes are Hodge on every member of the family iff the signature is `(p, p)`** | `lefschetz_hodge.py` `[script]`; S47 `WeilFamily` `[Lean]` |
| **Degenerations of cycles (S47)** | `W₀ = Im N ⊆ W₁ = ker N`, `N : Gr₂ ≅ Gr₀`; **the monodromy fixes a subtorus class iff `N` preserves the subtorus**; S46's pinches as theorems | S47 `Degenerations` `[Lean]` |
| **Intersections, isogenies, torsion (S47)** | `Γ_φ · Γ_ψ = deg(φ − ψ)`, `Δ · Γ_φ = deg(1 − φ)`, the Hodge index theorem on the graphs; the projection formula; S43's gap `64 = 4·4²` through the degree-4 isogeny; 11a1's torsion and `c₁₁ = 5` | S47 `Intersections`, `Isogenies` `[Lean]`; `torsion_tamagawa.py`, `isogeny_classes.py` `[script]` |
| **The open region, mapped (S47)** | the non-split Weil sixfold `det h = −3` (Witt index 2); the 20 open characters of `X^6_{44}`; the integral wall (index 1 for `g ≤ 3`, 2 for `g = 4, 5` with the claimed lower bound) | S47 `Discriminant`, `FermatSixfold`, `IntegralWall` `[Lean]`; `frontier_atlas.py`, `fermat_sixfold_44.py`, `integral_wall.py` `[script]` |
| **The Schottky and `τ` thread (S47)** | `S₈ = 0` in degrees `2, …, g` ⟹ `J⁽ᵍ⁾ = 0`; `J`'s coefficients from `Δ` through Kohnen's lift; `691E₈^{(4)} ≡ −405J` as Ramanujan's congruence lifted; every even unimodular lattice of rank 24 forces `τ ≡ σ₁₁ (mod 691)` | S47 `SchottkyCusp`, `LatticeCongruence` `[Lean]`; `ikeda_ratios.py`, `eisenstein_691.py` `[script]` |

Outside our build, but in Lean elsewhere (S43 stage 0(a)):
- Paul-Lez/HodgeConjecture states the conjecture with a real cycle class map;
- AxiomMath/MMP has a cycle class map into singular homology;
- TauCeti has Chow groups and singular cohomology with Künneth and cup product.

None of these is connected to our lattice Hodge structures, and the first two are on older Lean versions.

## 4. The gaps in our machinery (after S47)

1. **No cycle class map from Chow groups** (narrowed by S47).
   - Linear cycles are now an output: `abCycles` is built from subtori and is Hodge by a theorem
     (`abCycles_le_hodge`), so `hAlgHodge` is discharged for them.
   - Still missing: a map `CH^p(A) → H^{2p}(A, ℤ)`, and the analytic uniformisation `A(ℂ) = V/Λ` linking TauCeti's
     algebraic `AbelianVariety` to our lattices. That a complex subtorus is an abelian subvariety is `[source, S]`
     (`docs/S47-LIMITS.md`, W6).
2. **Exterior powers** (narrowed). S47 works with Mathlib's functorial `exteriorPower.map` on `ℝ^{2g}` in every
   dimension. Open: the comparison of circle-invariance with TauCeti's type decomposition; Künneth as a functor.
3. **Hodge ring against Lefschetz ring** (narrowed). The comparison is exact on nine test-beds (`[script]`); the Hodge
   side on the Weil family is Lean. The theorem "divisor algebra = Lefschetz invariants" in general is `[source, S]`.
4. **Families** (Hodge side closed). That the Weil classes are Hodge along the whole family is now a theorem
   (`weilClasses_circle_iff`). The algebraic side is the variational conjecture, a wall (§5).
5. **Degenerations** (narrowed). Monodromy invariance of subtorus classes is Lean; the limiting mixed Hodge structure
   and the theorem of the fixed part are not (`S47-LIMITS.md`, W3).
6. **The Schottky thread** (two of three closed).
   - `J⁽³⁾ = 0` now follows from the dimension fact `S₈(Γ₃) = 0` (Igusa, a named input) instead of a theta identity.
   - `J`'s coefficient ratios `1, −1, 2, 6, −12, 40` are explained by Kohnen's formula (`[script]`, S47 stage 9(b)).
   - Still open: agreement of the general Φ with the old degree-two `siegelPhi`.
7. **Beyond dimension 4** (mapped, not built). The first open cases are written in our coordinates (the `det −3`
   sixfold; `ξ₄₄ ⊔ (22)` on `X^6_{44}`); no construction reaches them.
8. **Integral classes in Lean** (new). Our classes live in `Λ^*V` over `ℝ`. Primitivity of `θ^c/c!`, indices,
   discriminant groups and torsion are `[script]` (`S47-LIMITS.md`, W4).

## 5. The walls (mathematical, not ours), and where each shows on our objects

The full ledger, with Lean names and what a new construction would need, is `docs/S47-LIMITS.md` (W1–W7).

| Wall | What it is | Where we see it |
|---|---|---|
| **Constructing cycles off CM points** | at CM points the symmetries give cycles (graphs); moving in moduli, the class stays Hodge but the cycle must be rebuilt | the four-curve products on `E_i⁴` do not deform along the Weil family (S43 stage 6); on a Weil-type Jacobian curve-built classes give `θ` only (S44); on a simple abelian variety with `End = ℤ` our cycle algebra is `ℚ[θ]` (S47 W1) |
| **Exceptional classes** | divisors generate the Lefschetz invariants, Hodge classes are the Hodge-group invariants | the Weil classes on nine test-beds: one central element of `u(H)` missing from `su(H)` (S47 W2); Mumford's `X²` is beyond our endomorphism-based test-beds |
| **The variational Hodge conjecture** | algebraic classes deform along Hodge loci (open); absolutely Hodge classes do (Principle B, a theorem) | the Weil class is algebraic at `E_i⁴` and Hodge on the family (`weilClasses_circle_iff`, `[Lean]`); VHC alone would finish it, Markman's sheaves do it |
| **Absolutely Hodge is not algebraic** | Deligne's theorem stops at absolute Hodge | exactly on the Weil classes (S43 stage 9) |
| **Integrality** | the integral conjecture fails in general | claimed for the minimal class in dimension `≥ 4`, found at the toroidal boundary with `M(K₅)`; Φ cannot see it (S46). Our closure reaches index 1 for `g ≤ 3` and, with the claimed lower bound, exactly 2 for `g = 4, 5` (S47 W4) |
| **The discriminant** | Markman's construction gives discriminant `(−1)ⁿ` only | the `det −3` Weil sixfold, identical to the split one over `ℝ`, Witt index 2 (S47 W5) |
| **Reaching the open region** | dimension `≥ 6` abelian; `X^6_{44}` | mapped in our coordinates (S47 stage 8): the non-split sixfold; the 20 conjugates of `ξ₄₄ ⊔ (22)`, a CM-abelian case by Shioda–Katsura |

## 6. The next batch (proposals after S47; the owner decides)

S47 carried out option A, with parts of B, C and D. Proposals:
- **S48. The Birch–Swinnerton-Dyer conjecture** (already on the roadmap, proposed). TauCeti states it; S47 stage 7
  supplies 11a1's torsion and `c₁₁ = 5`.
- **E. Integral classes in Lean.** The exterior algebra `Λ^*Λ` over `ℤ`: primitivity of `θ^c/c!`, the integral wall's
  index and S43's gap 64 as Lean statements. The smallest step that moves a wall (W4) inside Lean.
- **F. Analytic uniformisation and a cycle class map.** `A(ℂ) = V/Λ` for TauCeti's abelian varieties, then Plücker
  vectors as cycle classes of abelian subvarieties. Library-sized (W6); possibly a TauCeti contribution.
- **G. Limits in Lean.** The monodromy weight filtration on `Λ^k` and the limit Hodge filtration as a TauCeti
  `MixedHodgeStructure`; the fixed-part theorem as a named input (W3).
- **H. The leads** (`S47-LIMITS.md` §3, `[speculation]`): the `√3` descent for the non-split sixfold; the weight-13/2
  preimage `−11520·E₆(4z)θ` of `θ_{E₈⊕E₈}`; "at 4" three times.
