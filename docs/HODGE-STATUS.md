# Status: the Hodge thread (27 November 2026, after S51; rewritten 6 December 2026)

Where the workshop stands on the Hodge conjecture, what our own machinery can and cannot express, and the next batch.
The 27 Nov text covered rows S41–S48 and S51. The 6 Dec rewrite adds the work since then:
- `docs/REVIEW-2026-12-04.md` §1.1 and §3: Zeta12, the frames, the Siegel lifts and the `E₈` base;
- `docs/REVIEW-2026-12-06.md` §1: S72, S73's abelian surfaces, S75;
- S75's `ℓ`-adic realisation (`docs/ZETA-TATE-CONSOLIDATION.md` §6.4).
§1, §3, §4, §5 and §6 carry the updates. §2 is the 27 Nov source check, not repeated.

Grades as in the progress files: `[Lean]`, `[script]`, `[source, P]`, `[source, S]`, `[memory]`, `[hand]`. Claims
by others that are unrefereed are marked *claimed*. Nothing here is a claim of progress on the conjecture; the
workshop builds machinery and maps the ground.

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

**After S48** (`docs/S48-PACKAGE.md`). S48 ran the Hodge thread in tandem with the conjecture of Birch and
Swinnerton-Dyer, building cycles explicitly on both sides. On the Hodge side it added:
- the Abel–Jacobi curve class and its divided powers as Hodge classes on every principally polarised torus;
- integral statements in Lean (`θ^c/c!` primitive; S43's gap 64 as an index);
- the linear algebra of Markman's construction, and the Weil classes of `X × X̂` as Hodge classes at every `Z`;
- the shape of Markman's theorem with semiregularity as a named input;
- the comparison of our definition of Hodge class (fixed by the circle) with type `(k, k)`, on TauCeti's Hodge
  structures.
No wall of §5 moved. Algebraic classes are still an input to our Lean statements.

**Since 27 Nov.** The gains are test beds and tools, not new classes. Every Hodge class reached is still a product of
divisor classes, which on products of elliptic curves is classical (Imai 1976; Tate and Murasaki, as cited in S43).
The new objects are four:
- the first cycle that is not a subtorus: the Gross–Kudla–Schoen cycle on `C³`, on TauCeti's Chow groups (W1);
- integral principal polarisations of `Eᵍ` that are not products: Varley's fourfold at `i` (`g = 4`) and the
  Coxeter–Todd sixfold at `ρ` (`g = 6`) (W4 and the Schottky locus);
- the `ℓ`-adic realisation of `NS(E_i × E_i)` with its Galois action (S75). With it, the class-level step of Tate's
  conjecture for this surface over `ℚ` is a theorem (`tate_EiEi_rat_etale`);
- on the modular side, `J⁽⁴⁾ ≠ 0` with no named input, and `χ₁₀`, `χ₁₂`, `χ₁₄` as Hecke eigenforms (W7).

The largest gap is unchanged: there is no cycle class map from Chow groups. The GKS cycle's Künneth computation stops
exactly there (W6).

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
| **The curve class everywhere (S48)** | `γ = Σ a_k ∧ b_k` and every `γ^d/d!` are Hodge at every `Z ∈ ℍ_g`; `Λ(A)` on bivectors; Poincaré's formula as a named input | S48 `AbelJacobiClass` `[Lean]` |
| **Integral classes (S48)** | `θ^c/c!` over `ℤ`, primitive, saturated, `θ^c` divisible by exactly `c!`; the ring map `Λ^*ℤ^{2g} → Λ^*ℝ^{2g}`; **`Λ²ℤ⁴/(NS ⊕ T) ≅ (ℤ/2N)²`**, index 64 at `N = 4` | S48 `IntegralClasses`, `GlueIndex` `[Lean]` |
| **Markman's linear algebra (S48)** | `ΛM` as the spinor module of `M* ⊕ M`; the pure spinor `exp(tΘ)`, its annihilator, `η² = −d`, `Ωⁿ = n!·Λ^{2n}W`; the spinor square `4ⁿΩⁿ/n!` (`n ≤ 3`); **the Weil classes of `X × X̂` are Hodge at every `Z`**; `η` commutes with the complex structure iff `J` preserves the form | S48 `SpinorModule`, `SecantSpinor`, `WeilHodge` `[Lean]`; `markman_spinors.py`, `markman_ei4.py`, `secant_sheaf.py` `[script]` |
| **The shape of Markman's theorem (S48)** | for signature `(n, n)`, semiregular transport (a named input) implies the Weil classes are algebraic at every member; for `p ≠ q` they are not Hodge; weights | S48 `MarkmanShape` `[Lean]`, conditional |
| **The definition of Hodge class (S48)** | on a pure Hodge structure of weight `2k`: type `(k, k)` iff fixed by the circle of the Deligne torus; a functorial lemma (complex-linear maps carry Hodge classes to Hodge classes) | S48 `CircleType`, `WeilHodge` `[Lean]` |
| **Extensions (S48)** | a point of a torus as an extension class; extensions on TauCeti's `MixedHodgeStructure`; the Tate parameter as the class in `Ext¹(ℤ, ℤ(1))`, monodromy, cokernel of `N` | S48 `PointExtension`, `MixedExtension`, `TateExtension` `[Lean]` |
| **Correspondences and genus 2 (S48)** | the isogeny cycles `T_n` on `E_i × E_i`; `X₀(23) ⊂ J₀(23)`: `NS = ℤθ ⊕ ℤθ₂`, rank exactly 2, the curve and its image under the Hecke unit | S48 `HeckeCycles` `[Lean]`; `x0_23_exact.py` `[script]` |
| **Tate packages (Zeta12, 1–4 Dec)** | `E_ρ × E_ρ`: `NS` of rank 4, pole orders 3 over `ℚ` and 4 over `ℚ(√−3)` equal to the invariant ranks, with Frobenius on `NS` modelled (`frobClassRho`); `E_i × E_ρ`: `NS = ⟨E × 0, 0 × E⟩`; invariant counts in every codimension of `E_i^a × E_ρ^b`, with a permutation model of Frobenius as input; odd cohomology of `Eᵃ` | `Zeta12/GaloisRho`, `TatePoleRho`, `IdealSumRho`, `MixedProduct`, `AllGenera`, `OddRows` `[Lean]` |
| **A cycle that is not a subtorus (Zeta12)** | the Gross–Kudla–Schoen cycle on `C³`, on TauCeti's Chow groups; its class vanishes in a Künneth model only; the Abel–Jacobi point of `Δ_e` on `C₁₂` is not torsion of order `≤ 1000`, with the Abel–Jacobi formula as a named input | `Zeta12/GKSCycle` (`gks`), `GKSKunneth`, `HarmonicPalindrome`, `HarmonicStokes` `[Lean]`; a certified script |
| **Integral principal polarisations (frames)** | frames are principal polarisations of `Eᵍ`; non-product ones from `g = 4` at `i` (Varley's fourfold) and `g = 6` at `ρ` (Coxeter–Todd); "realised ⟺ Jacobian" by hand | `Hub/FrameComplex`, `GaussianE8`, `HexFrames`, `EnergyCount`, `BlockRealise` `[Lean]`; `[hand]` |
| **Theta constants** | Poisson summation for `|θ[a, b](Z)|²` in every genus; the `K₁₂` ratios `1 : 1/3 : 1/9`; Varley's `J/f₄² = 35/81` by hand | `Hub/ThetaPoisson`, `K12ThetaConst`, `ThetaLanden` `[Lean]`; `[hand]` |
| **Abelian surfaces through `ℤ[i]` and `ℤ[√−2]` (S73, 5–6 Dec)** | `NS(E_i × E_i)` as Hermitian matrices over `ℤ[i]`, with its Mukai lattice and one principal polarisation; a genus-two curve on `E_{√−2}²`; Bolza's period matrix, its stabiliser `GL₂(𝔽₃)` and its ten even theta constants | STRUCTURES 1.65–1.69, 1.73, 1.74, 1.77, 1.78, 1.80, 1.82 `[Lean]` |
| **The `ℓ`-adic realisation (S75, 6 Dec)** | `T_ℓ` of isogenies and of `[i]`; `cycleClass : NS → ℤ_ℓ² × End(T_ℓ E)`, Galois-equivariant and injective on `NS`; over `ℚ̄`, the pole order of `L(H²(E_i × E_i), s)` at `s = 2` is the rank of the classes whose `ℓ`-adic realisations the Galois group fixes, namely 3 (`tate_EiEi_rat_etale`). The identification with `H²_ét(E × E, ℤ_ℓ(1))` (Künneth, the Weil pairing) is classical and not formalised | `S75/TateHom`, `GaussianCM`, `EtaleRealisation` `[Lean]`; `ZETA-TATE-CONSOLIDATION.md` §6.4 |
| **Hodge = Tate over `ℚ(i)`; the four curves `ℓ`-adically (S75, link C2)** | over `ℚ(i)` every class of `NS(E_i × E_i)` has a Galois-fixed realisation: rank 4 = the pole order over `ℚ(i)` = the rational Hodge rank (S52); `Gal(ℚ̄/ℚ)` fixes the realisations of `E × 0`, `0 × E`, `Δ` and sends `Γ_i` to `Γ_{−i} = 2[E × 0] + 2[0 × E] − Γ_i` | `S75/TateGaussEtale` `[Lean]`; `ZETA-TATE-CONSOLIDATION.md` §6.5 |
| **The ladder read arithmetically (S75, link C2)** | over a field `F`, `T_ℓ[α]` is Galois-equivariant iff `α ∈ End_F(E_i)`, and the Galois-fixed classes of `NS(E_i × E_i)` are `ℤ² × End_F`: `ρ_F = 2 + rank End_F` (3 over `ℚ`, 4 over `ℚ(i)`); `E_i × E_ρ` is the bottom rung (`Hom = 0`), and Frobenius on its `H²` has the eigenvalue `p` with multiplicity 2 off `p ≡ 11 (mod 12)`, 4 on it, and `p²` with multiplicity 6 over `𝔽_{p²}` there (supersingular) | `S75/ArithmeticLadder`, `S75/MixedLadder` `[Lean]`; `ZETA-TATE-CONSOLIDATION.md` §6.6–§6.7 |
| **Glue group as a braiding (S75, link C2)** | S48's glue map for `E_i × E_{Ni}` is the pairing with `T` mod `2N`; the `NS` discriminant form read through it is S76's `⟨2N⟩ ⊕ ⟨2N⟩`, Gauss sum `2N·i` (central charge 2); at `N = 4` order 64, Gauss sum `8i` | `S75/GlueBraiding` `[Lean]`; `ZETA-TATE-CONSOLIDATION.md` §6.8 |
| **Weil-type curves `y² = x·h(x²)` (S75, link C2)** | `σ_c(x, y) = (−x, cy)` in every genus; at `h = t + a₄` it is TauCeti's `[i]` on `y² = x³ + a₄x`; Galois conjugates `σ_c` to `σ_{τc}`; `σ*(xᵏ dx/y) = (−1)ᵏ c · xᵏ dx/y`, eigenvalue counts `(⌈g/2⌉, ⌊g/2⌋)`: `(1, 0)` at `g = 1`, `(2, 2)` at `g = 4` (S44's Weil type) | `S75/WeilTypeCurve` `[Lean]`; `ZETA-TATE-CONSOLIDATION.md` §6.9 |
| **The modular side (W7)** | `J⁽⁴⁾ ≠ 0` with no named input; the Serre point `Θ_L^{(h)}(Z) = θ(Z ⊗ G)`; `χ₁₀`, `χ₁₂`, `χ₁₄` Hecke eigenforms; plus spaces of half-integral weight with Kohnen's count | `Hub/SchottkyCount`, `SerrePoint`, `Siegel/` `[Lean]`; `S47-LIMITS.md` W7 |

Outside our build, but in Lean elsewhere (S43 stage 0(a)):
- Paul-Lez/HodgeConjecture states the conjecture with a real cycle class map;
- AxiomMath/MMP has a cycle class map into singular homology;
- TauCeti has Chow groups and singular cohomology with Künneth and cup product.

None of these is connected to our lattice Hodge structures, and the first two are on older Lean versions.

## 4. The gaps in our machinery (after S48; updated 6 Dec 2026)

1. **No cycle class map from Chow groups** (narrowed by S47).
   - Linear cycles are now an output: `abCycles` is built from subtori and is Hodge by a theorem
     (`abCycles_le_hodge`), so `hAlgHodge` is discharged for them.
   - Still missing: a map `CH^p(A) → H^{2p}(A, ℤ)`, and the analytic uniformisation `A(ℂ) = V/Λ` linking TauCeti's
     algebraic `AbelianVariety` to our lattices. That a complex subtorus is an abelian subvariety is `[source, S]`
     (`docs/S47-LIMITS.md`, W6).
   - 5 Dec 2026: neither TauCeti (301 `cycleClass` hits) nor DeepMind's PaperLib constructs one. PaperLib's
     `CycleClassAssignment` is a structure field defined on cycles. Its `ComplexTorus/*` is the analytic side with no
     link to algebraic abelian varieties (`docs/PAPERLIB-SCAN-2026-12-05.md` §2).
   - 6 Dec 2026: for `E_i × E_i` the `ℓ`-adic side is built (S75, §3). It is a map on the lattice `NS`, Galois
     equivariant, not a map from cycles. Zeta12's `GKSKunneth` stops at the same missing map from Chow groups.
2. **Exterior powers** (narrowed). S47 works with Mathlib's functorial `exteriorPower.map` on `ℝ^{2g}` in every
   dimension. Open: the comparison of circle-invariance with TauCeti's type decomposition; Künneth as a functor.
   S48: on any TauCeti Hodge structure of weight `2k`, fixed by the circle is type `(k, k)`
   (`mem_piece_iff_circle_fixed`). What remains is one object, the Hodge structure on `Λ^k` of a torus
   (`docs/S48-PROGRESS.md`, CS5).
3. **Hodge ring against Lefschetz ring** (narrowed). The comparison is exact on nine test-beds (`[script]`); the Hodge
   side on the Weil family is Lean. The theorem "divisor algebra = Lefschetz invariants" in general is `[source, S]`.
4. **Families** (Hodge side closed). That the Weil classes are Hodge along the whole family is now a theorem
   (`weilClasses_circle_iff`). The algebraic side is the variational conjecture, a wall (§5).
   S48: the algebraic side as two named inputs (a seed at one member, and `SemiregularTransport` along a connected
   family), and the conditional theorem (`weil_algebraic_of_semiregularTransport`).
   S51: the seed is placed, since `X × X̂` is S47's member `seedP Z` (`seed_member`, `[Lean]`). The transport now asks
   for one `K`-rational polarisation of every member (`IsKRational`, `IsPolarisedBy`). Without it the input was false:
   S47's family contains non-algebraic tori (stage 15(b), finding F5).
   S77 (7 Dec 2026): the seed is discharged at `k = 2`. At every seed both Weil classes are real combinations of
   products of two divisor classes (`weil_mem_divisorProducts`, `HodgeSeed/SeedDischarge.lean`), so the transport
   theorem holds with `hseed` replaced by "`Alg` contains the products of divisor classes at the seed"
   (`weil_algebraic_on_weilFamily_two`). `SemiregularTransport` is the one input with content left.
5. **Degenerations** (narrowed). Monodromy invariance of subtorus classes is Lean; the limiting mixed Hodge structure
   and the theorem of the fixed part are not (`S47-LIMITS.md`, W3). PaperLib proves Deligne's monodromy weight filtration
   over any ring (`existsUnique_isMonodromyWeightFiltration`). Its LMHS is a predicate, with no Schmid limit and no fixed
   part (`docs/PAPERLIB-SCAN-2026-12-05.md` §3).
6. **The Schottky thread** (two of three closed).
   - `J⁽³⁾ = 0` now follows from the dimension fact `S₈(Γ₃) = 0` (Igusa, a named input) instead of a theta identity.
   - `J`'s coefficient ratios `1, −1, 2, 6, −12, 40` are explained by Kohnen's formula (`[script]`, S47 stage 9(b)).
   - Still open: agreement of the general Φ with the old degree-two `siegelPhi`.
   - 4 Dec 2026: `J⁽⁴⁾ ≠ 0` with no named input (`schottky_four_ne_zero`); `J⁽³⁾ = 0` is still conditional on Igusa
     (`S47-LIMITS.md` W7).
7. **Beyond dimension 4** (mapped, not built). The first open cases are written in our coordinates (the `det −3`
   sixfold; `ξ₄₄ ⊔ (22)` on `X^6_{44}`); no construction reaches them.
8. **Integral classes in Lean** (narrowed by S48 and S51; S51: the fibres and graphs span the Hodge classes of every
   `E × E′` over `ℤ`, `integralHodgeConjectureFor_prod`, `[Lean]`). Primitivity of `θ^c/c!` in every dimension, and the index and
   quotient group of `NS ⊕ T` in `Λ²ℤ⁴` for `E_i × E_{Ni}`, are `[Lean]`. Still `[script]` or absent: the integral
   wall's lower bound, torsion in cohomology (`S47-LIMITS.md`, W4). Discriminant groups in general are now Lean:
   TauCeti's `DiscriminantGroup`, with S76's braidings, gluing and Weil representation (`TauTrack/Braiding/`). They
   are not yet tied to `NS ⊕ T`. Integral principal polarisations of `Eᵍ` are Lean (the frames, §3).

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

**Movement since 27 Nov** (from `REVIEW-2026-12-04` §3.1, updated 6 Dec):
- W1, non-linear cycles: shortened. The GKS cycle is a genuine cycle on `C³`, a curve cube, not an abelian variety.
- W2, W3, W5: untouched.
  - Every new class is a product of divisors.
  - The cusp work is not a variation of Hodge structure.
  - `K₁₂ = E_ρ⁶` is CM.
- W4, integrality: adjacent. Integral principal polarisations of `Eᵍ` are Lean, but are not yet tied to the minimal
  class.
- W6, the cycle class map: untouched for Chow groups. S75's `ℓ`-adic map on `NS(E_i × E_i)` realises the lattice,
  not cycles.
- W7, the modular side: shortened in degrees 2 and 4 (`S47-LIMITS.md` W7, rewritten 6 Dec).

## 6. The next batch (proposals after S48; the owner decides; S51's candidates are in §7)

S47 carried out option A, with parts of B, C and D. S48 carried out the row on the conjecture of Birch and
Swinnerton-Dyer in tandem with this thread, and proposal E (integral classes in Lean). Proposals:
- **F. Analytic uniformisation.** `ℂ/Λ ≅ E(ℂ)` for an elliptic curve, in Lean. It would turn two `[script]` links of S48
  into theorems: that the Heegner points are the images of the CM points, and that the lattice of `f` is the
  lattice of 11a1 (the Manin input). Library-sized; possibly a TauCeti contribution. For abelian varieties in
  general it is the old proposal F (W6).
- **G. Limits in Lean.** The monodromy weight filtration on `Λ^k` and the limit Hodge filtration as a TauCeti
  `MixedHodgeStructure`; the fixed-part theorem as a named input (W3). S48's `tateExtension` is the first case.
- **I. Exterior powers of Hodge structures** (`docs/S48-PROGRESS.md`, CS5). The one object needed to apply
  `mem_piece_iff_circle_fixed` to our classes.
- **J. The form of weight 3/2** (CS4): the two ternary forms for level 37, then `c(d) = b(d)` coefficient by
  coefficient.
  Status (4 Dec 2026): the target law `HalfIntegralLaw 148 3 1` and the map from Jacobi forms of index 37 to it
  are in Lean (`Siegel/PlusSpaceLevel.lean`, `Siegel/HalfIntegralLaw.lean`). The ternary forms and a Jacobi form
  of weight 2 and index 37 are not.
  Status (6 Dec 2026): the image theorem at every prime index (`Siegel/PlusSpaceLevelImage.lean`, 5 Dec;
  `GENUS-TWO-GOALS.md` P2) holds for even `k ≥ 4`. Weight 3/2, which J needs, is `k = 2` and lies outside it. The
  ternary forms are still not built.
- **K. Schoen's surfaces in coordinates** (CS1): the classes of the three lifts of the canonical `ℙ²` as vectors of
  `Λ⁴H₁` of a Prym fourfold.
- **H. The leads** (`S47-LIMITS.md` §3 and `docs/S48-PROGRESS.md`, "Leads", `[speculation]`).
- **S49** (on the roadmap, proposed): spinors and Hilbert spaces.

## 7. Two rank ladders (S51, 27 November 2026)

The account is `docs/S51-PACKAGE.md`; terms are in `docs/DICTIONARY.md` §12. Tate's form of the conjecture, the
pole at the edge, is the cycle ladder's twin of the order of zero at the centre in Birch–Swinnerton-Dyer.

- **`ρ = 2, 3, 4` on products of two elliptic curves** `[Lean]`. The Hodge classes are `ℤ² ⊕ Hom(E, E′)`, spanned over
  `ℤ` by fibres and graphs (Lefschetz `(1,1)`, classical). The intersection form is `U ⊕ (Hom, −2·deg)`. `ρ = 4` iff
  `τ` is quadratic. Over `𝔽_p` `[script]`: the pole of order 4 and `#Br(E × E) = n²` (Artin–Tate, Milne 1968).
- **Codimension 2 and 3 on `Eⁿ`.** Products of divisors span `Hdg⁴` for `n = 2, 3` `[Lean]` and `n ≤ 6` `[script]`;
  `Hdg⁶(E⁶)` of dimension 175 and 400 `[script]`; integral index 1 for `n ≤ 4` `[script]`. Classical (Murasaki,
  Tankeev, Murty); the Lean is a coordinate check.
- **The Weil classes.** The seed `X × X̂` is S47's member `seedP Z` `[Lean]`. Its Weil classes are Lefschetz classes:
  `[hand]` from `lefAct_kLinear_det_one` `[Lean]`, with Milne 1999 `[memory]`. The polarised transport is S48's input,
  corrected in S51 15(b). Products of divisors stop at the seed: off it the Lefschetz group is `U(H)` and the Weil
  classes are exceptional (S47 5(a)).
- **What did not move.** The walls of §5. No cycle class map. Exterior powers of Hodge structures (CS5).
- **S51's candidates for the next batch** (Hodge side; the owner decides): `IsPolarisedBy H (seedP Z)` for the
  Weil-type form of `X × X̂`; a rename of one of S48's two `weilRe`, so that `hseed` follows from `weil_mem` in Lean (done another way in S77:
  `hseed_two`, with no rename);
  CS5; Schoen's surfaces (CS1, the target `Jfam 2 2 Q`).

## 8. The base case seen by Frobenius, and an eta power for the transcendental part (S54, 27 November 2026)

Account: `docs/S54-PROGRESS.md`. As of 27 Nov, when S54 was still running.

- **`[Lean]` `trace_H2_eq_eta`** (`S54/Hodge16.lean`): for `E_i : y² = x³ − x` and every odd prime `p`,
  `2p + a_p² = 3p + χ₋₄(p)·p + c_p(η(4z)⁶)`. The left side is the trace of Frobenius on `H²(E_i × E_i)` (Künneth,
  `[hand]`). On the right, `3p` is the three Hodge classes over `ℚ` (`E × 0`, `0 × E`, `Δ`), `χ₋₄(p)·p` is the fourth
  (`Γ_i`, over `ℚ(i)`), and the rest is the `p`-th coefficient of the eta power `η(4z)⁶`.
- **What it says about the base case** ("four curves give everything", S43): the four Hodge classes of
  `E_i × E_i` are exactly the part of `H²` on which Frobenius has eigenvalue `±p`. The transcendental lattice, of
  rank 2 and type `(2, 0) + (0, 2)`, is a cusp form of weight 3: `η(4z)⁶`. Tate's conjecture for this surface,
  prime by prime, with the eta power as the reason nothing else is algebraic.
- **`[Lean]` `modularity_curve32`** (`S54/Eta32Form.lean`): the curve itself is the eta quotient `η(4z)²η(8z)²`, at
  every prime, with no input. Both statements come from Jacobi's triple product in a finite, formal form
  (`S54/TripleFinite.lean`). (First written "which neither library had": wrong. TauCeti has the analytic identity,
  `TauCeti.hasSum_qTheta_mul_tprod_one_sub_pow`; corrected 27 Nov 2026.)
- **`[Lean]` `modularity_curve27`** (`S54/Eta27Form.lean`, 27 Nov 2026 evening): the same at level 27. The curve
  `E_ρ : y² + y = x³` is the eta quotient `η(3z)²η(9z)²` at every prime, with no input, and
  `2c(N) = Σ A` over `A² + 27B² = 4N`, `A ≡ 2 (mod 3)`: the theta series of `1 + 3ℤ[ω]` with the point as its weight
  (`two_mul_coeff_eta27Series_hecke`). CS-C4-27 in `docs/S54-PROGRESS.md`, first recorded as a wall, is closed.
- **`[Lean]` `trace_H2_curve27`** (`S54/Hodge27.lean`, 27 Nov 2026 evening): for every prime `p ≠ 3`,
  `2p + a_p² = 3p + (p/3)·p + c_p(F)` with `F = η(3z)²η(9z)²·Θ_hex(3z) = Σ_{α ≡ 1 (mod 3)} α²·q^{N(α)}`, `Θ_hex` the
  theta series of `ℤ[ω]`. The four Hodge classes of `E_ρ × E_ρ` are `3p + χ₋₃(p)·p`; the transcendental lattice is
  the weight-3 form `F`. At `i` the same factorisation holds, `η(4z)⁶ = η(4z)²η(8z)²·θ(4z)²`
  (`eta16Series_eq_eta32Series_mul`): at both tori the transcendental part of `H²(E × E)` is the form of the curve
  times a theta series of the curve's lattice, i.e. the lattice sum with weight `α²` in place of `α`.
  `F` is the `q`-expansion of a cusp form of weight 3 on `Γ₁(27)` (`eta27HexForm`, `trace_H2_curve27_form`,
  `S54/Hodge27Form.lean`), built from TauCeti's `Θ_{A₂}` and level raising.
- **What did not move.** No cycle class map; the Künneth step is `[hand]`.
