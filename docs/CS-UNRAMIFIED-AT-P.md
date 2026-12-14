# Construction sheet: the Kolyvagin classes at the places above `p`

Status: plan, 14 December 2026. Target: `Ш(11a1/ℚ)[p] = 0` for every prime `p`, hence the full Birch–Swinnerton-Dyer formula for 11a1 (`birchSwinnertonDyer_curve11a2_of_sha_split`, `Index11/ShaInert.lean`).

**Update (14 Dec 2026, later).** Stage 1 is done (STRUCTURES 1.264): (U) is `Unramified.isCoboundary₁_of_unramified_of_good`, the lemma of §2 is `DescentDatum.pointRes_classQ_eq_zero_of_unramified_good` (with `2 ≠ 0` in `L` as its one side condition), the chain is `Kolyvagin/MainGood.lean`, and `Index11/ShaAllPrimes.lean` has `torsionBy_sha_curve11a2_eq_bot : p ≠ 11 → Ш[p] = 0` and BSD for 11a1 from `Ш[11] = 0`. Stage 2 (§4) is done as well (STRUCTURES 1.266): `Unramified/{Node, SplitNode, CohomologySplitNode}.lean`, `Kolyvagin/UnramifiedSplitNode.lean`, `Index11/ShaEleven.lean` with `torsionBy_sha_curve11a2_eq_bot_of_prime` and `birchSwinnertonDyer_curve11a2`. The proof uses the index bound `[E : E₀] ≤ max(4, v(Δ_min)) ≤ 10` rather than the exact value 5, and needs no splitting of 11 in `K`.

## 1. Where the hypothesis "`p` inert in `K`" is used

`kolyvagin_selmer_eq_span` (`Kolyvagin/Main.lean`) assumes `(h1) : (Ideal.span {(p : 𝓞 K)}).IsPrime`. It is used once, in the local Selmer condition of the classes `κ_n` at a place `w ∣ p`: when `w = (p)` and `p ∤ n`, the place splits completely in the ring class field `K[n]` (`localGalois_le_fixingSubgroup_ringClassFieldOf_of_inert`), so `κ_{n,w}` is the Kummer class of a point of `E(K_w)`.

Nothing else in the argument uses it: the Chebotarev step, the finite–singular comparison at the Kolyvagin primes, the reciprocity sum and the descent to `ℚ` are stated for any odd `p` with surjective `ρ̄_p`.

## 2. The statement that replaces it

Let `w ∣ p`, `p ∤ n`, `L = K[n]_{w'}`, `G = Gal(L/K_w)`. Then `L/K_w` is unramified, `G = ⟨σ⟩` is cyclic, `res_L κ_{n,w}` is the Kummer class of `P_n ∈ E(L)`, and the image of `κ_{n,w}` in `H¹(K_w, E)[p]` lies in `H¹(G, E(L))[p]`.

> **(U)** If `E` has good reduction at `w`, then `H¹(G, E(L))[p] = 0`.

With (U) as a fourth alternative in `IsSelmerAway`, hypothesis (h1) disappears, and for 11a1 one field gives every `p ∉ {2, 5, 11}`: `K = ℚ(√−7)` for `p ≠ 7`, `ℚ(√−2)` for `p = 7`. The non-divisibility of the Heegner points by every `n ≥ 3` is already proved (`Index11/AllPrimes.lean`); `Ш[2] = 0` and the case `p = 5` are in `Index11/ShaInert.lean`.

When `p` splits in `K`, `K_w = ℚ_p` and `L` is an unramified extension of `ℚ_p` with `p` odd; that is the only case needed.

## 3. Proof of (U): objects and steps

Objects: the reduction `E(L) → Ẽ(k_L)`; its kernel `E₁(L)`; the filtration `E_m(L)` (points with `v(x) ≤ −2m`); `G` acting on all of them.

- **U1 (reduction is onto).** `0 → E₁(L) → E(L) → Ẽ(k_L) → 0` is exact (Hensel; the curve is smooth).
- **U2 (the formal part).** `H¹(G, E₁(L)) = 0`. For cyclic `G` this says: if `N(P) = 0` then `P = σQ − Q`. The quotients `E_m/E_{m+1}` are `k_L` with `G` acting through `Gal(k_L/k)` (the uniformiser `p` is fixed by `G`); a trace-zero element of `k_L` is `σx − x` (count: the kernel of the trace and the image of `σ − 1` both have `|k_L|/|k|` elements); successive approximation converges because `E₁(L)` is complete for the filtration.
- **U3 (the special fibre).** `H¹(G, Ẽ(k_L)) = 0`: if `N(P̄) = 0` then `P̄ = Fr(Q̄) − Q̄` with `Q̄ ∈ Ẽ(k_L)`. Lang's theorem gives `Q̄ ∈ Ẽ(k̄)` (TauCeti: `Hom.pointMap_surjective` applied to `1 − π`), and `Fr^m Q̄ − Q̄ = N(P̄) = 0` puts it in `Ẽ(k_L)`.
- **U4.** The long exact sequence gives `H¹(G, E(L)) = 0`.

In the form the code needs (cyclic `G = ⟨Φ⟩` of order `n`):

> **(U)** If `a ∈ E(L_n)` and `(1 + Φ + … + Φ^{n−1})a = 0`, then `a = Φb − b` for some `b ∈ E(L_n)`.

No restriction to `e = 1` or to the `p`-part is needed.

## 4. The prime `p = 11`

At `w ∣ 11` the reduction is split multiplicative and `Δ = −11⁵`. The analogue of (U):

> **(U′)** `H¹(G, E(L))[11] = 0` for `L/ℚ₁₁` unramified.

Steps: `E⁰(L)` (points with non-singular reduction) maps onto `Ẽ_ns(k_L) ≅ k_L^×` with kernel `E₁(L)`; `H¹(G, k_L^×) = 0` (Hilbert 90) and U2 give `H¹(G, E⁰(L)) = 0`; if `N·E(L) ⊆ E⁰(L)` with `11 ∤ N`, then `N` kills `H¹(G, E(L))`, and its 11-torsion vanishes. The component group has order 5; the missing fact is `5·E(L) ⊆ E⁰(L)`.

TauCeti has the bound: `index_nonsingularReduction_baseChange_le_of_isUnramified` gives `[E(L) : E⁰(L)] ≤ max 4 v(Δ_min) = 5 < 11` for every unramified `L`, so the index is prime to 11 and kills the component part of the 11-torsion. `E⁰/E₁ ≅ k_L^×` is `nodeAddEquiv`, with Frobenius acting as `[q]` (`map_frobeniusAlgHom_eq_zsmul`).

The other hypotheses at `p = 11`: `ρ̄₁₁` is surjective (`torsionCoeff_surjective_11a1` needs only `p ≠ 2, 5`); condition (h3) concerns places `w ∤ p`, all of good reduction when `p = 11`.

## 5. Order of work

1. U2 and U1 for an unramified extension of `ℚ_p`: the statement is local and independent of the rest.
2. U3, then (U); the new alternative in `IsSelmerAway`; remove (h1) from the chain; `Ш(11a1)[p] = 0` for all `p ≠ 11`.
3. (U′) and `p = 11`.

## 6. What the libraries provide (scan of 14 December 2026)

Paths: `TC/` = `tau-track/.lake/packages/TauCeti/TauCeti/`, `EC/` = `TC/AlgebraicGeometry/EllipticCurve/`. Mathlib itself has none of these (directory `AlgebraicGeometry/EllipticCurve/` listed: no kernel of reduction, Tate curve or isogenies).

| Need | Declaration | Location |
|---|---|---|
| the interface | `IsSelmerAway`; `DescentDatum.isSelmerAway`, `HeegnerSystem.isSelmerAway_kappa` (three alternatives at a finite place) | `Kolyvagin/SelmerSystem.lean:70`, `Kolyvagin/HeegnerLocal.lean:223, 258` |
| the model proof | `pointRes_toPointH1_descentClass_eq_zero_of_split`, `pointRes_classQ_eq_zero` (the split case; never touches `E[p]`) | `Kolyvagin/HeegnerLocal.lean:66, 54`; `Kolyvagin/DescentClass.lean:298` |
| `K[n]/K` unramified at `w ∤ n` | `inertia_le_fixingSubgroup_ringClassFieldOf` | `Kolyvagin/RingClassTower.lean:529` |
| Frobenius and inertia generate | `topologicalClosure_zpowers_sup_separableClosureInertiaSubgroup` | `Kolyvagin/UnramifiedEvaluation.lean:58` |
| U1 | `reductionHom_surjective`, `nonsingularReductionHom_surjective` | `EC/Affine/Point/GoodReduction.lean:146`, `NonsingularReduction.lean:347` |
| reduction and Frobenius | `cast_reductionHom_map_eq_map_frobeniusAlgHom` | `EC/Affine/Point/Frobenius/Reduction.lean:170` |
| U2: `E₁` and its filtration | `kerReduction`, `formalPointAddEquivKerReduction`; `formalPointFiltration`, `mem_formalPointFiltration_iff_valuation_xCoord`; `formalAddEval_sub_add_mem` | `EC/FormalGroup/Point/KerReduction.lean:69, 92`; `Point/Depth.lean:70, 125`; `FormalGroup/PairEval.lean:433` |
| U2: cyclic group, complete filtration | `isZero_tateCohomology_of_filtration`, `isZero_tateCohomology_negOne_of_filtration`; the same theorem for units, `isZero_tateCohomology_unitFiltration_zero_of_isUnramified` | `TC/RepresentationTheory/Homological/TateCohomology/Filtration.lean:249, 185`; `TC/NumberTheory/LocalField/UnitFiltration/Unramified.lean:92` |
| U2: graded pieces | `isCoboundary₁_of_isCocycle₁_of_aut` (additive Hilbert 90); `IsGalois.normalBasis` | `TC/FieldTheory/GaloisCohomology/AdditiveHilbert90.lean:82`; Mathlib |
| U3: Lang | `Hom.pointMap_surjective`, `oneSubFrobeniusIsogeny`, `pow_ofIsogeny_baseChangeFrobenius_pointMap_eq_self_iff_mem_range_map` | `EC/Isogeny/Hom/Ring.lean:164`, `Isogeny/OneSubFrobenius/Basic.lean:50`, `Isogeny/Frobenius/FiniteExtension.lean:51` |
| U′: components | `index_nonsingularReduction_baseChange_le_of_isUnramified`, `index_nonsingularReduction_eq_of_tangentQuadratic_root` | `EC/Affine/Point/Index/Unramified.lean:81`, `SplitReduction.lean:958` |
| U′: the node | `nodeAddEquiv`, `map_frobeniusAlgHom_eq_zsmul`; `FiniteField.norm_surjective` | `EC/Affine/Point/Singular.lean:597`, `Frobenius/Node.lean:103`; Mathlib |
| 11a1 at 11 | `tamagawaNumberAt_E11Q_placeEleven` (`c₁₁ = 5`), `eq_zero_of_nsmul_eq_zero_of_coprime` | `Szpiro/Tamagawa11.lean:121`, `Kolyvagin/LocalTorsion.lean:245` |

Residue characteristic `≠ p` is used in the second alternative of `isSelmerAway_kappa` at two points, both false at `p`: inertia fixes a `p`-division point (`HeegnerLocal.lean:94`), and the count "Kummer image = unramified classes" (`:146`). The new lemma has the shape of the split case:

```
DescentDatum.pointRes_classQ_eq_zero_of_unramified_good
  [IsIntegral 𝒪[L] (W⁄L)] [(integralModel 𝒪[L] (W⁄L)).IsElliptic]
  (hunr : ∀ g ∈ separableClosureInertiaSubgroup L, absoluteGaloisGroupMap ρ g ∈ N) :
  W.pointRes ρ D.classQ = 0
```

Other uses of conditions on `p` in the chain: `p ≠ 5` in `galRep_surjective_11a1` (sharp) and in (h3) at 11; `p ≠ 11` only in (h3) (`eq_zero_of_nsmul_eq_zero_curve11a2_placeEleven`, `Main.lean:2365`). For `p = 11`: (h2) holds, (h3) is empty at the places above 11, (h5) holds, and the Heegner system is built for every prime.

Not found in any library searched (TauCeti, Mathlib, `morley-smith-formal`, DeepMind formal-papers and AxiomMath by code search; no local clones of CFSG or Stacks): Mazur's control theorem, Iwasawa theory of Selmer groups, Kato's Euler system. The route above needs none of them.
