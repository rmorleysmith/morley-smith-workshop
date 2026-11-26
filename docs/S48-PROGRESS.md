# S48 progress: Hodge and BSD in tandem, by building cycles explicitly

Brief: `docs/RALPH-S48.md`. Plan: `docs/S48-PLAN.md`. Launched 26 Nov 2026 on the owner's word ("I'd like to progress
both of them in tandem … we need to start creating and showing algebraic cycles explicitly"; "one at a time"; "I'm
happy for you to start it with this plan").

**Grading tags.** `[Lean]` proved in Lean, no `sorry`; `[script]` asserted by a script that has been run;
`[source, P]` the paper's own text was read, `[source, S]` a later source states it; `[memory]` not yet checked;
`[hand]` computed by hand here, to be asserted; `[speculation]` a lead, claims nothing. No statement here claims
novelty, or progress on the Hodge conjecture or BSD. Unrefereed claims are cited as "claimed".

**Key facts carried forward.**
- **Hom against Ext.** A Hodge class is a map `ℤ(−p) → H^{2p}`; a rational point is an extension of `ℤ` by `H₁(E)`.
- **Special points plus transport.** Heegner points: CM points through the modular parametrisation. Markman: the
  Abel–Jacobi curve through Orlov's equivalence and a deformation theorem.
- **Four curves** (S43), **the split** (S44–S46), **the walls W1–W7** (`docs/S47-LIMITS.md`).
- **The Heegner numbers** (owner, 11 Nov 2026): the class-number-one discriminants. Of the nine, 11 splits in the
  fields of `2, 7, 19, 43`; the probe used the first three.

## Stage table

| Stage | Content | Status | Commit |
|---|---|---|---|
| 0(a) | Library scan (Mathlib, TauCeti pin and upstream, AxiomMath, open Mathlib PRs); this file | done 26 Nov 2026 | see git log |
| 0(b) | Sources graded in `docs/S48-SOURCES.md` (Markman's two papers; van Geemen, Schoen, Milne; Zagier, Gross–Kohnen–Zagier; LMFDB); the plan regraded (17 items; two corrections: the range of `d` in the secant sheaf, and Schoen's method) | done 26 Nov 2026 | see git log |
| 1 | A1: Heegner points on 11a1 as theorems (script with `D = −43`; on the curve; infinite order) | | |
| 2 | B1: the Abel–Jacobi curve class `γ` is Hodge for every `Z ∈ ℍ_g` | | |
| 3 | D2, D1: the secant count; `Λ*H¹` as a Clifford module | | |
| 4 | A3: Hecke correspondences on `E_i × E_i` | | |
| 5 | C1: points as extensions | | |
| 6 | D3: Markman at `n = 1, 2` in our coordinates | | |
| 7 | B2 and the eta congruence mod 11 | | |
| 8 | A2: Gross–Zagier and Gross–Kohnen–Zagier numerically | | |
| 9 | C2: the Tate parameter as an extension class | | |
| 10 | B3: `X₀(23) ⊂ J₀(23)`, exact | | |
| 11 | Integral classes in Lean | | |
| 12 | BSD for 11a1, conditional, against TauCeti's statement | | |
| 13 | D4 and the `(p, p)` comparison | | |
| 14 | The package | | |

## The queue (plan §5; one result at a time)

| # | Result | Grade now | Target | Stage | Status |
|---|---|---|---|---|---|
| 1 | Three (then four) Heegner points on 11a1: on the curve, of infinite order | `[script]` | `[Lean]` | 1 | next after stage 0 |
| 2 | `γ` is Hodge on every principally polarised torus | `[Lean]` on `E_i^g` | `[Lean]`, all `Z` | 2 | |
| 3 | The secant sheaf count `m = d + 1`, `k = 1` | `[hand]` | `[script]` | 3(a) | |
| 4 | Hecke correspondences on `E_i × E_i` | `[hand]` | `[Lean]` | 4 | |
| 5 | `η(z)²η(11z)² ≡ Δ (mod 11)` | `[script]` | `[Lean]` | 7 | |
| 6 | Points as extensions | `[memory]` | `[Lean]` | 5 | |
| 7 | The Clifford module; Markman at `n = 1` | `[memory]` | `[Lean]` | 3(b), 6 | |
| 8 | `θ^c/c!` primitive; S43's gap 64 | `[script]` | `[Lean]` | 11 | |
| 9 | Gross–Zagier, Gross–Kohnen–Zagier numerically | new | `[script]` | 8 | |
| 10 | BSD for 11a1, conditional | pieces `[Lean]` | `[Lean]`, conditional | 12 | |
| 11 | `X₀(23) ⊂ J₀(23)`, exact | `[script]`, numerical | `[script]`, exact | 10 | |
| 12 | Circle-invariants are the classes of type `(p, p)` | `[source, S]` | `[Lean]` | 13 | |

## Components (filled as they are proved)

| Component | Declaration | File | Grade |
|---|---|---|---|
| **Heegner points on 11a1, probe**: periods of seven elements of `Γ₀(11)` in `ℤΩ + ℤω₂` (`Ω = 5L(f, 1)`); `z = Ω/5 ↦ (16, −61)`; `φ(τ_D)` for `D = −7, −8, −19` equals `((1 − √−7)/2, −2 − 2√−7)`, `(−3 + √−2, 3 + 3√−2)`, `(−7 + 2√−19, 37 + 2√−19)` to 60 digits; each on the curve exactly | asserts A–D | `scripts/numerics/heegner_points_11a.py` | `[script]` (mpmath; the on-curve check exact) |

## Open problems

(none yet)

## Construction sheets

The three sheets of the plan (§6) were regraded in stage 0(b); the plan holds their full text.
- **CS1.** A cycle for the Weil class off the CM point (W2, W3). **Changed by the sources**: see below.
- **CS2.** The non-split Weil sixfold; the split eightfold `A × B` with `B` on the Shimura curve of discriminant 6
  (`[hand]`; the sixfold-to-fourfold step it imitates is `[P]`).
- **CS3.** Rank two (389a1, generators `(0, 0)` and `(1, 0)`, `[S]`).

### CS1, after the sources: Schoen's cycles are explicit

- **Objects** (`[P]`, van Geemen §7; Schoen 1988, Thm 3.2).
  - A curve `C₃` of genus 3, and a subgroup `G₃` of order 3 in its Jacobian. They define an unramified cyclic triple
    cover `π : C₇ → C₃`, with `C₇` of genus 7 and a covering automorphism `α` of order 3.
  - The **Prym variety** `P`: the connected kernel of the norm map `J(C₇) → J(C₃)`. It has dimension 4, and
    `J(C₇)` is isogenous to `J(C₃) × P`. Through `α`, `ℚ(√−3)` acts on `P`, of Weil type `(2, 2)`, with `det H = 1`.
  - The symmetric products `S⁴C₃` and `S⁴C₇` (unordered 4-tuples of points), and the canonical linear system
    `|K| ≅ ℙ² ⊂ S⁴C₃`: the effective canonical divisors, which is the fibre of the Abel–Jacobi map `S⁴C₃ → Pic⁴(C₃)` over
    the canonical class.
- **Maps.** `S⁴C₇ → T → S⁴C₃`, with `T → S⁴C₃` an unramified cyclic triple cover; and
  `φ : S⁴C₇ → J(C₇) → P` (Abel–Jacobi, then the projection to the Prym).
- **How they interact.** `ℙ²` is simply connected, so its preimage in `T` is three disjoint copies `S₁, S₂, S₃`. Their
  lifts to `S⁴C₇`, pushed forward by `φ`, are three surfaces in `P`. Linear combinations of their classes span the
  Weil classes. The moduli of pairs `(C₃, G₃)` has dimension 6 and maps onto a dense part of the 4-dimensional Weil
  family, so this covers the general member.
- **Why it escapes the additive obstruction** (`[hand]`). The sum `S₁ + S₂ + S₃` is a pull-back and gives a Lefschetz
  class. A single `S_i` is a component, picked out by the covering group; it is not built from curves by addition.
  Milne's own remark is the same point: a push-forward from a general variety need not be Lefschetz (`[P]`).
- **For `ℚ(i)`** (`[P]`, van Geemen 7.4): a cyclic subgroup of order 4 in `J(C_{h+1})` gives a tower of unramified double
  covers `C_{4h+1} → C_{2h+1} → C_{h+1}`. The Prym of the top cover has dimension `2h` and is of Weil type for `ℚ(i)` with
  `det H = 1`. For fourfolds, `h = 2`: `C₉ → C₅ → C₃`.
- **What is missing in our framework.** The classes of the three surfaces as vectors of `Λ⁴H₁(P)` in coordinates. With
  them, "this explicit vector is Schoen's cycle and it is a Weil class" would be a statement we could check exactly.
  Computing them needs the homology of the cover, which S36's Manin-symbol methods do not reach.
- **To read.** van Geemen §7 (three pages); Schoen 1988 §§2–3.

New sheets are added here as the loop meets them: objects in our coordinates, how they interact, what cannot work
and why, what works nearby, what is missing, what to read.

## Leads

(`[speculation]`; the owner decides)

- **The Legendre function `Q`** (stage 0(a)). TauCeti's `Analysis/SpecialFunctions/LegendreQ/Basic.lean` is the only
  upstream file that cites Gross–Zagier. Its docstring says the Green function of the hyperbolic Laplacian, in
  Gross–Zagier's normalisation, is the Legendre function `Q_{s−1}` (`[source, P]`, the docstring); Gross–Zagier use it
  for the archimedean height of Heegner points (`[memory]`). S45 worked with the same Laplacian (Epstein zeta,
  `det′Δ`), so stage 8's heights may connect to the systole work.

- **The fibre over the canonical point** (stage 0(b)) `[speculation]`. Schoen's surface is the fibre of an Abel–Jacobi
  map over one special point (the canonical class), split by a cover. Heegner points are images of special points
  under an Abel–Jacobi map. Both are "special point plus Abel–Jacobi"; in Schoen's case the cycle is the fibre, in
  Heegner's it is the image. Whether the parallel goes further is open to us.

## Stage 0(a): library scan (26 Nov 2026)

Local: TauCeti at the pin `522d48f` and its Mathlib. Upstream: `gh search code` on `TauCetiProject/TauCeti` and on the
`AxiomMath` organisation; open Mathlib pull requests.

**What exists, by stage.**

| Stage | Needed | Found | Where |
|---|---|---|---|
| 1 | points over a quadratic field | `QuadraticAlgebra/` (`Basic`, `Defs`, `Int`, `Rat`, `Discr`, `NormDeterminant`), `Zsqrtd/` | Mathlib |
| 1 | infinite order of a point | `not_isOfFinAddOrder_of_coprime`: over a Dedekind domain `A`, reduction at two primes of good reduction; `dvd_addOrderOf_reductionHom`; used for `(0, 0)` on 37a1 | TauCeti `EllipticCurve/Affine/Point/InfiniteOrder.lean`, `TorsionReduction.lean`, `MordellWeil/WorkedExamples/Curve37a1.lean` |
| 1 | the curve, the twist | `curve11a2` (= Cremona 11a1), 37a1; `quadraticTwistOf t n` with its invariants (`Δ` scales by `D⁶`) | TauCeti `WorkedExamples.lean`, `QuadraticTwist/Basic.lean` |
| 1, 8 | heights | `CanonicalHeight/` (`Basic`, `Limit`, `Isogeny`), `MordellWeil/NaiveHeight.lean`, `Regulator/` | TauCeti |
| 1 | `ℂ/Λ ≅ E(ℂ)` | the Weierstrass `℘` function only; no uniformisation of a Weierstrass curve | Mathlib `Analysis/SpecialFunctions/Elliptic/Weierstrass.lean` |
| 2 | Hodge classes of the Siegel torus | `siegelACS Z`, `siegelHodgeStructure` (ours); `stdForm_circle` on `E_i^g` (S47) | `TauTrack/Siegel/Hodge.lean`, `S47/Divisors.lean` |
| 3, 6 | Clifford modules | `contractLeft`, `changeFormEquiv` (Clifford ≃ exterior, as modules); Clifford modules along algebra maps; highest-weight vectors from isotropic subspaces; `Spin/`, `GSpin/`, `HyperbolicPair.lean` | Mathlib `CliffordAlgebra/Contraction.lean`; TauCeti `CliffordAlgebra/Module/`, `Annihilation.lean` |
| 3, 6 | pure spinors, the spinor variety, `S ⊗ S ≅ Λ*V` | not found | |
| 4 | graphs on `E × E` | `endoGraph`, `reducedClass`, `endoGraph_mul_endoGraph`, `diag_mul_endoGraph` | ours, `S47/Intersections.lean` |
| 5, 9 | mixed Hodge structures | `MixedHodgeStructure` (weight filtration over `ℚ`, Hodge filtration over `ℂ`, purity of graded pieces), morphisms, strictness, Deligne splitting, an abelian category; Tate structures and twists | TauCeti `Geometry/Hodge/Mixed/`, `Tate/` |
| 5, 9 | `Ext¹` of mixed Hodge structures, extension classes | not found | |
| 7 | Frobenius on power series | `PowerSeries.expand` (substitute `Xⁿ`); a Frobenius substitution `f((1 + X)^p − 1)`; no `f^p = expand p f` over characteristic `p` found by name | Mathlib `PowerSeries/Expand.lean`; TauCeti `PowerSeries/FrobeniusBasis.lean` |
| 7, 12 | the cusp class | `cuspidalIndex` (Mazur's `n`; `n = 5` at 11); the theorems about the class itself "are not proved here" | TauCeti `EisensteinIdeal/CuspidalIndex.lean`; ours `Manin/Level11Order.lean` proves order exactly 5 |
| 8, 10 | modular symbols | Manin symbols and relations, Hecke operators, the period map and pairing | TauCeti `ModularForms/ModularSymbols/`; ours `Manin/LevelN.lean` |
| 12 | the BSD statement | `WeierstrassCurve.BirchSwinnertonDyer E`, `bsdQuotient` (`Ω·Reg·#Ш·∏c_p/#E_tors²`), real period, Tamagawa numbers (type `I₅` at 11), Selmer groups, Ш for isogenies | TauCeti `BirchSwinnertonDyer/`, `RealPeriod/`, `Tamagawa/`, `TateAlgorithm/`, `GaloisCohomology/` |
| 1, 8 | Heegner points, Gross–Zagier, the modular parametrisation as a map to the curve | **not found**, at the pin or upstream; "Heegner" hits are the class-number-one problem (`ClassNumberOne/HeegnerNumbers.lean`) and one mention in `LegendreQ/Basic.lean` | |
| 3, 13 | Fourier–Mukai, semiregularity | not found (derived categories exist, 139 files) | |
| 8 | half-integral weight forms, Kohnen's plus space, Waldspurger | not found | |

**Upstream and elsewhere** (26 Nov 2026): `gh search code` on `TauCetiProject/TauCeti` for "Heegner point",
"GrossZagier", "modularParametrization", "pureSpinor", "FourierMukai" and "MixedHodgeStructure extension class"
returned only `LegendreQ/Basic.lean`; on `AxiomMath`, only a TeX file; no open Mathlib pull request mentions Heegner.

**Consequences for the design.**
- **Stage 1.** The reduction certificate works over a Dedekind domain, so it can be applied either to the point over
  the ring of integers of `ℚ(√D)` or to the rational point on the quadratic twist. The second needs only `ℤ`; choose
  after writing the twist points in stage 1(a).
- **Stage 3.** Mathlib's `contractLeft` and `changeFormEquiv` give the Clifford action on the exterior algebra;
  the hyperbolic form on `H¹ ⊕ (H¹)*` and the even/odd splitting are to be assembled from them.
- **Stages 5, 9.** Extensions must be built by hand on TauCeti's `MixedHodgeStructure`: a rank-3 lattice with a
  two-step weight filtration.
- **Stage 7.** The Frobenius identity for power series over `ZMod p` is probably a short new lemma on top of
  `PowerSeries.expand`; search by statement before writing it.

## Stage 0(b): sources (26 Nov 2026)

The record is `docs/S48-SOURCES.md`; its §6 is the regrading table. In short:
- **Confirmed** `[P]`: pure spinors and maximal isotropic subspaces; `exp(√−d·Θ)` as the pure spinor of the
  `K`-structure; `ℓ ⊗ τ(ℓ) ↦ ∧^{2n}W` (Markman, Prop. 1.2.1); the secant sheaf `I_{d+1 translates}(Θ)`, which is what
  the plan's hand computation found; Buchweitz–Flenner as quoted; Milne's "direct images of Lefschetz classes are
  Lefschetz" for abelian varieties; Zagier's `b(d) = c(d)` on 37a1 and Gross–Kohnen–Zagier's Theorem C; LMFDB data
  (Manin constant 1 for 11a1; 389a1).
- **Corrected.**
  - The secant sheaf needs `d ≥ 3` in Markman's §1.4. For `ℚ(i)` the plan now takes `d = 4` (five translates).
  - Schoen's method is an explicit construction on Prym varieties, not what the plan first said. CS1 is rewritten
    above.
- **Still `[memory]`**: Carlson's theorem, the Beilinson–Bloch statement, Poincaré's formula, the Gross–Zagier
  constant, Bertolini–Darmon–Prasanna, Zhang. Each is needed only at its own stage (5, 2, 8, statements), and is to be
  read there.
- **Reading method.** Three fetch agents; five PDFs they could not read were converted locally with `pdftotext` and
  searched (treated as data).
