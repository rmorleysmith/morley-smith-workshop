# PaperLib against our walls (5 Dec 2026)

This file records two read-only scans of DeepMind's `google-deepmind/formal-papers` (PaperLib), made at HEAD
`642cfe616ff9` on 5 Dec 2026. The owner asked for them: look for cycle class map machinery, and for anything that
unblocks the walls we have met.

- One scan covered the Hodge walls: S47-LIMITS W6 and W7, and HODGE-STATUS §4.
- The other covered the arithmetic walls: S74 §4, GENUS-TWO-GOALS, S48, S58 and S65.

PaperLib is AI-generated, and its README says to expect mistakes. A file counts as **proved** below if a grep of its
PaperLib import closure finds no `megatheorem`, `sorry` or `axiom`. No closure was built, no `#print axioms` was run,
and the TauCeti code inside a closure was not scanned. A **megatheorem** is PaperLib's name for a stated theorem
whose proof is left as a hypothesis. We never import one silently: if we use one, it is recorded as a named cited input.

Working files (listings, search results, fetched sources), in the session scratchpad:
- `/tmp/claude-1000/-home-rms-Math/b52a6dd6-1791-4af0-b55a-7688ad5bb8d1/scratchpad/paperlib-hodge/`
- `/tmp/claude-1000/-home-rms-Math/b52a6dd6-1791-4af0-b55a-7688ad5bb8d1/scratchpad/paperlib-arith/`

## 1. Pins

| | PaperLib | Ours (tau-track) |
|---|---|---|
| Lean | v4.36.0 | v4.37.0-rc1 |
| Mathlib | `fc4f59e577fe` (16 Nov) | `31ce06eaadf4`, 153 commits ahead |
| TauCeti | `d91980bdc255` (19 Nov) | `0ebf08ec8a` (1 Dec), 14,273 commits ahead, 0 behind |

- Both of PaperLib's pins are ancestors of ours.
- Of the 137 TauCeti modules imported across the Hodge closures, 7 have moved or gone at our pin:
  - `Geometry.Hodge.Dual`, `Hodge.WeightOne.RiemannForm`, `Gamma.Vertical`, `Curvature.Scalar` and
    `Liouville.VectorField` are now directories;
  - `NumberTheory.IntegralLattice.EvenUnimodularGenus` is now `EvenUnimodular/Genus`;
  - `ProjectiveSpectrum.PolynomialQuotient` is gone.
- So porting a file needs import fixes. PaperLib also depends on cslib and cslib-frontier.

## 2. The cycle class map

- **PaperLib.** No cycle class map is constructed anywhere.
  - The only one is a structure field, `CycleClassAssignment.cycleClassMap : cyclesOfDimension X k →+ H^{2p}(X^an; ℤ)`,
    in `AlgebraicGeometry/HodgeStructure/CattaniDeligneKaplan.lean` (13-module closure).
  - The map and its Hodge property are inputs, and the map is defined on cycles, not Chow classes.
  - The only instance uses the trivial Hodge–Tate family, where all of `H^{2p}` is of type `(p, p)`.
  - CDK algebraicity is proved only for that family and for the base cases `Spec ℂ`, `Spec ℂ × ℂ` and `ℙⁿ`.
- **TauCeti at our pin.** `grep cycleClass` gives 301 hits. They are:
  - `Chow/Basic.lean`, `cycleClass : cyclesOfDimension X k →+ ChowGroup X k`, which is the quotient map;
  - `Chow/TopDimension.lean`, `cycleClassEquiv`;
  - graph `PathGroup.cycleClass`, Galois and Kummer cocycle classes, and a sheaf-cohomology resolution class.

  None of them lands in Betti, Hodge, de Rham or étale cohomology.
- **Uniformisation `A(ℂ) = V/Λ`.** Absent.
  - PaperLib's `AbelianVariety/ComplexTorus/*` does not import TauCeti's algebraic `AbelianVariety` or `Analytification`.
  - Its only uniformisation is for genus-one Riemann surfaces (`Geometry/Complex/UniformizationTorus.lean`).

So W6 stands. Its three missing pieces, uniformisation, `CH^p → H^{2p}` and compatibility with Plücker vectors, are
missing from PaperLib too.

## 3. Hodge-side hits

All paths are under `PaperLib/`. Every closure listed was clean.

| Topic | File | Main declarations | Status | Wall | Usable now? |
|---|---|---|---|---|---|
| Poincaré dual class | `AlgebraicTopology/PoincareDuality/ShriekPushforward/Umkehr.lean`, `Duality/PoincareDuality.lean` | `poincareDualClass`, `poincareShriek`, class `IsPoincareDualitySpace` | proved; the PD-space property is an assumed instance | W6 | partly |
| Analytification | `AlgebraicGeometry/Analytification/*` | `Scheme.Analytification` (ℂ-points with the analytic topology) | proved; topology only, no complex structure | W6 | topology only |
| Complex tori `V/Λ` | `AbelianVariety/ComplexTorus/{Basic, Isogeny, NeronSeveri, Rosati, PoincareReducibility, PeriodMatrix, CMSplitting, SimplePicardBounds}.lean` | `IsSubtorusSubspace`, isogenies, Appell–Humbert `NeronSeveri`, `picardNumber`, `IsPolarizable`, Poincaré reducibility, Picard number of products | proved | W1, W6, HODGE-STATUS §4.1 | yes, analytic side; **no link** to TauCeti's `AbelianVariety` |
| Weil type, Hodge–Weil space | `AbelianVariety/ComplexAbelianVariety/{WeilType, HodgeWeil}.lean` (closure 20) | `IsWeilType`, `weilHermitianDiscriminant ∈ ℚˣ/Nm(Kˣ)`, `hodgeWeilSubspaceQ`, `finrank_hodgeWeilSubspaceQ = 2`, a Gaussian fourfold witness | proved; linear algebra only, **no theorem that HW is Hodge or algebraic** | W2, W5 | yes (the discriminant) |
| Abelian subvarieties | `AbelianVariety/AbelianSubvariety.lean` | `IsAbelianSubvariety`, cosets | proved | W6 | algebraic side only |
| Monodromy weight filtration, LMHS | `LinearAlgebra/HodgeStructure/{MonodromyWeight, LimitingHodge}.lean`, `AlgebraicGeometry/PolarizationsLimitingMixed/*` | `existsUnique_isMonodromyWeightFiltration` (Deligne, any ring); `IsPolarizedLimitingMHS` | filtration proved; the LMHS is a predicate, with no Schmid limit and no theorem of the fixed part | W3, HODGE-STATUS §4.5 | yes, the filtration on `Λ^k V` |
| Mumford–Tate, Hodge groups | `HodgeStructure/PeriodDomainsMaps.lean` | `mumfordTateGroup`, `specialMumfordTateGroup` | definitions and Tate witnesses | W2 | definitions |
| Néron–Severi, Hodge index | `HodgeStructure/NeronSeveri/*`, `Divisor/VarietyDivisor/PicardNeronSeveri.lean` | `Hg^p(H)`, the Hodge index theorem, algebraic `NeronSeveriGroup` | proved; **no `c₁` into `H²`** | HODGE-STATUS §4.8 | partly |
| Siegel modular forms | `NumberTheory/ModularMaassL/SiegelJacobiHilbertBianchi/{Siegel, SiegelPhi}.lean` | `SiegelModularForm`, `ScalarSiegelCuspForm`, `siegelPhi`, genus 1 ≃ Mathlib | proved; **no dimension theorems in degree ≥ 2** | W7 | definitions |
| Igusa ring | `Automorphic/SiegelThreefold/{SiegelIgusaBase, SiegelIgusaRing, SiegelIgusaTheta}.lean` | `igusaDim`, `ψ₄, ψ₆, χ₁₀, χ₁₂, χ₃₅` in formal theta-coordinate rings | combinatorial only (monomial counts, not `dim S_k(Γ₂)`) | W7 | no, for `S₈(Γ₂) = 0` |
| Kneser neighbours | `NumberTheory/IntegralLattice/NeighborWalk.lean` | `neighborGraph`, `adj_checkerboardPlusLattice_d16PlusTwoNeighbor` (explicit `D₁₆⁺` to `E₈ ⊕ E₈`), genus invariance | proved; no theta series of degree `> 1` | W7 | yes, after import renames |
| Genus-one uniformisation | `Geometry/Complex/UniformizationTorus.lean` | genus-1 surface ≅ `ℂ/(ℤω₁ + ℤω₂)` | proved | W6 | no |

TauCeti at our pin already has the degree-1 identity `θ_{E₈⊕E₈} = θ_{D₁₆⁺}`
(`NumberTheory/ModularForms/ThetaSeries/RankSixteen.lean`).

## 4. Arithmetic hits

| Topic | File | Main declarations | Status | Wall | Usable now? |
|---|---|---|---|---|---|
| `ρ_f` for a newform | `NumberTheory/GaloisDeformation/ModularGaloisRep.lean` | `HeckeRing.GL2.Newform.exists_galoisRep_adicCompletion`, `coleman_edixhoven_weight_two` | **megatheorem**: continuity, oddness, irreducibility, unramified outside `Np`, trace, determinant. **Nothing on the local shape at `p` or at `q ∣ N`** | S74 §4 (e) | only as a cited input |
| `ρ`, partly constructed | `NumberTheory/GaloisRepresentation/ModularNewform/{NewformGaloisAssembly, ModularCurveDescent}.lean` | `exists_galoisRep_adicCompletion_of_trace_det` (`ρ` a hypothesis → odd, Ribet-irreducible, integral lattice); `_of_ellipticCurve` (**`ρ` from the Tate module**, weight 2); `_of_algModel_and_igusa` (needs `HasAlgModelAndIgusa`) | proved, clean (22 and 45 modules); general weight hypothesis-driven | S74 §4 (e) | weight 2 from `E` only; 3 TauCeti imports missing at our pin |
| Ordinary, Steinberg local shape | `ModularityLifting/HidaFamily/ControlTheorem.lean`, `GaloisRepresentations/RibetLevelLowering/SteinbergFrobeniusTrace.lean` | `hOrd_free_finite_and_control`; `IsSteinbergFrobCompatible` | megatheorem; abstract predicates | S74 §4 (c), (e) | no |
| Fontaine–Laffaille | `GaloisDeformation/FontaineLaffaille/{Defs, FilteredPhiModule, CrystallineTangentDim, ExtensionCocycle}.lean` | `FLModule`, strictness, duals, Mazur's inequality; `dim H¹_f` on the FL side | proved | S74 §4 (c) | module side only; **no realization functor** |
| Period rings | `GaloisRepresentation/FontaineTheory/{ThetaKernel, TiltPerfection}.lean`, `RingTheory/Perfectoid/DeRhamPeriod.lean`, `FontaineTheory/KisinFiniteHeight.lean` | `θ` with principal kernel `(ξ)`, Galois-equivariant tilt, `B_dR⁺`, Breuil–Kisin modules | proved | S74 §4 (c) | infrastructure; **no `A_cris`** |
| Global cohomology | `Iwasawa/PoitouTateEtaleGreenbergDuality/{GlobalEulerPoincare, PoitouTateDuality}.lean`, `GaloisRepresentations/AuxiliaryPrimeSystem/GreenbergWilesDuality.lean` | `shaOneS`, `shaTwoS`, local duality and Euler characteristic for Tate twists, `bockstein_euler_rank_eq_of_mod_card` | proved, but **Tate's global Euler characteristic is a hypothesis (`heuler`)** and **Poitou–Tate exactness a structure field (`range_locDual_eq_orthogonal`)** | S74 §4 (d) | the `Ш¹_S`, `Ш²_S` definitions |
| **Kummer count** | `NumberTheory/GaloisCohomology/KummerSelmerCard.lean` | `natCard_unramifiedOutsideKummerCohomology`: `#H¹_{ur∉S}(G_F, μ_n) = #μ_n(F) · n^{|S|+#∞−1} · #Cl_S(F)[n]`; `natCard_selmerGroup_numberField` | proved; closure is this one file | S74 §4 (d) | **yes**: all 8 imports exist at our pin. For `k(ω⁻³)` it needs the `ω`-eigenspace step over `ℚ(μ_ℓ)` |
| BSD | `ModularityLifting/EllipticModularityCorollaries.lean`, `AlgebraicGeometry/AbelianVariety/BirchSwinnertonDyer.lean` | `gross_zagier_kolyvagin` (analytic order ≤ 1 ⇒ rank = order, `Finite E.sha`) | **megatheorem** | S48 | only as a cited input |
| Gross–Zagier, Kolyvagin pieces | `ModularForms/GrossZagierProjection.lean`, `ModularityLifting/KolyvaginDerivatives.lean` | holomorphic projection, Sturm's formula; Kolyvagin derivatives on cyclotomic units (not Heegner points) | proved | S48 | no |
| Half-integral weight | `ModularForms/HalfIntegral/{Basic, Eisenstein, LFunction, Fricke, ThetaWitness}.lean` | `HalfIntegralCuspForm` on `Γ₀(4N)`, `shimuraJ`, Petersson product, L-function with Fricke equation; `θ(2z)Δ(z) ∈ S_{25/2}(Γ₀(4))` | proved; **no plus space, no Shimura map** | GENUS-TWO P2 stage 5, W7 | a type exists |
| Theta decomposition, Kohnen | `ModularForms/JacobiForms/{ThetaDecomposition, EichlerZagierJacobi}.lean` | Eichler–Zagier Thm 5.1; `kohnenScalarLinearEquiv` (index 1, coefficients) | proved | P2 | overlaps our stages 1–3 |
| Saito–Kurokawa, Yoshida, paramodular | `Automorphic/SiegelThreefold/{SiegelGritsenkoLift, SiegelParamodBase, AndrianovSpinorEuler}.lean` | index-1 Maass/Gritsenko lift on coefficients, Hecke equivariance; `yoshidaSatake` (Satake data only); local `K(pⁿ)` | proved | P3, P4 | overlaps ours; no Yoshida lift |
| `Sp(ℤ) → Sp(𝔽_p)` | `LinearAlgebra/SymplecticGroup/{EuclideanGeneration, ElementaryTransvection}.lean` | `stdSymplecticSubgroup_eq_symplecticElemSubgroup_of_euclideanDomain` (Kopeiko), `…_of_isLocalRing`, `map_symplecticElemSubgroup_eq_of_surjective` | proved, clean (15 modules) | S58 | **surjectivity follows in a few lines**; port needed (2 TauCeti imports missing) |
| Strong approximation | `Automorphic/StrongApproximation.lean` | `IsStrongApproximationPair` | a predicate | S58 | no |
| Local Siegel series | `Automorphic/SiegelThreefold/SiegelKatsuradaSeries.lean` | `katsuradaLocalSiegelSeries`, functional equation, `p`-scaling | proved, but the polynomial *is* the definition; no link to the singular series or `E⁽²⁾_k` | S65 `p = 2` | cross-check only |

`NumberTheory/WhittakerShimuraKummerEisenstein` treats Hermitian (`U(n, n)`) Siegel Eisenstein series, not `Sp₄`.

## 5. Verdict per wall

| Wall | Verdict |
|---|---|
| W6, cycle class map and uniformisation | not unblocked (§2) |
| W7, `S₈(Γ₂) = S₈(Γ₃) = 0`, `dim S₈(Γ₄) = 1` | not; Siegel forms are definitions, the Igusa ring is combinatorial |
| W7, `Θ⁽³⁾_{E₈⊕E₈} = Θ⁽³⁾_{D₁₆⁺}` by Kneser | partly: the explicit 2-neighbour step is proved; no degree-3 theta series |
| W7, half-integral weight with the plus space | partly: the type exists; no plus space, no Shimura map |
| W3, HODGE-STATUS §4.5, degenerations | partly: Deligne's monodromy weight filtration is proved; the LMHS and the fixed part are not |
| W2, W5, Weil classes | partly: the Weil discriminant and the Hodge–Weil plane as linear algebra; nothing on Hodge or algebraic |
| S74 §4 (c), FL in higher rank, `A_cris/ℓ` | not: module side and `θ`, tilt, `B_dR⁺` only |
| S74 §4 (c), peu ramifié condition for `χ̄³` | not |
| S74 §4 (d), the `ω⁻³` plane | partly: the Kummer count is proved and portable. Not needed: the plane was proved the same day by explicit Kummer classes (S74 §3i) |
| S74 §4 (e), integral `ρ_f` in weight 4 | not: a megatheorem, with no local shapes. The weight-2 elliptic case is proved |
| GENUS-TWO, Waldspurger, Shimura correspondence, Kohnen–Zagier, Yoshida, paramodular | not |
| S58, `Sp_{2g}(ℤ) → Sp_{2g}(𝔽_p)` | unblocked by route, after a port |
| S65, Siegel series at `p = 2` | not |
| S48, rank ≥ 2, Heegner points, finiteness of Ш | not; Gross–Zagier–Kolyvagin is a megatheorem |

## 6. Absences (searches with no relevant hit, 5 Dec 2026)

Coverage limits:
- GitHub code search may not index every file. It did find the three identifiers it was tested on.
- The `formal-papers-2024`, `-2025` and `-2026` period-repo trees were truncated at about 57,000–69,000 entries each.
- The PaperLib tree was listed in full (84,018 `.lean` files in 189,020 paths).

Hodge searches:
- Exact phrases, 0 hits: "Lefschetz (1,1)", "Lefschetz theorem on (1,1)", "absolutely Hodge", "variational Hodge",
  "theorem of the fixed part", "etale cycle class", "fundamentalClass Chow", "Shimura correspondence", "Shimura lift",
  "Schottky form", "siegelThetaSeries", "thetaSeries E8", "exteriorPower HodgeStructure", "Kunneth HodgeStructure",
  "HodgeConjecture", "uniformization abelian", "analytification abelian variety", "complex subtorus abelian
  subvariety".
- Token searches, 0 hits: `subtorus abelian subvariety`, `D16 E8 theta series`, `Mumford-Tate group abelian variety`.
- Token searches with only irrelevant hits: `absolute(ly) Hodge`, `variational Hodge conjecture`, `secant sheaf`,
  `Markman`, `Schottky`, `Poor Yuen`, `Torelli Jacobian`, `Weil intermediate Jacobian algebraic cycle`, `AbelJacobi`,
  `Waldspurger` (local toric periods only), `Kohnen` (coefficient level only), `plus space halfIntegral`,
  `HodgeStructure prod tensor exterior`, `Kunneth singularCohomology`.
- Path listing:
  - PaperLib has no exterior-power, tensor or Künneth Hodge-structure file;
  - `formal-conjectures` has no Hodge, Chow, Siegel or abelian-variety file.

Arithmetic searches:
- No relevant hits: `ShimuraLift`, `shimuraLift`, `ShimuraCorrespondence`, `KohnenZagier`, "EichlerZagier Kohnen",
  `halfIntegralWeight`, `crystallineRep`, "crystalline representation", "FontaineLaffaille functor",
  "FLModule AbsoluteGaloisGroup", `globalEulerCharacteristic`, `peuRamifie`, `IsOrdinaryAt`, "decompositionGroup
  Newform", "rank two elliptic", "symplecticGroup ZMod surjective".
- Near-misses:
  - `MazurWiles`: one JSON taxonomy file.
  - "Steinberg Newform": one annotation file.
  - `Heegner`: no `.lean` hits.
  - `Acris`: no arithmetic hits.
  - `Paramodular`: only `SiegelParamodBase`.
  - `yoshidaLift`: one mention, in `Automorphic/ExteriorStdPol4.lean`.
- No files are named for Heegner, peu ramifié, `A_cris`, Shimura lift, Kohnen–Zagier, paramodular or Waldspurger's
  formula. The only Gross–Zagier file is `ModularForms/GrossZagierProjection.lean`.

## 7. What to take, in order of yield (proposals; the owner decides)

1. **The Kummer count** (`KummerSelmerCard.lean`, one file, imports at our pin). With an `ω`-eigenspace step over
   `ℚ(μ_ℓ)`, this is the route to the lower bound `#H¹(G_{ℚ,S}, k(ω⁻³)) ≥ ℓ²` (S74 §3h). Superseded 5 Dec 2026: the
   lower bound is proved by two explicit Kummer classes (S74 §3i); the general count remains useful for other `ℓ`.
2. **`Sp(ℤ) ↠ Sp(𝔽_p)`** from Kopeiko's elementary generation (15 modules, 2 imports to fix). This closes S58's open
   reduction map.
3. **Kneser's `D₁₆⁺ ↔ E₈ ⊕ E₈` neighbour step** (`NeighborWalk.lean`), for the degree-3 theta identity of W7.
4. **Deligne's monodromy weight filtration** (`MonodromyWeight.lean`), for degenerations (W3).
5. **The complex torus API** (`ComplexTorus/*`): an analytic home for W6's subtori. It still lacks the link to
   algebraic abelian varieties.
