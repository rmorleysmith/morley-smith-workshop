# The modular triangle and its corners: where the theory plugs into the corpus

Map compiled 16 Dec 2026 by an agent, read only, at the owner's request; reviewed before commit. The corrections in §0
items 1, 5 and 6 and the lattice `T(E_i × E_i) = ⟨2⟩²` were checked and applied to VOLUMES §12 and STRUCTURES 1.324.

## Roots and versions

| Short name | Absolute root | Version read |
|---|---|---|
| `W` | the formal-workshop root | branch `deep/2026-12-14-part2`, including commit `c3c2901` (VOLUMES §12.6) |
| `TT` | `W/tau-track/TauTrack` | the same worktree |
| `TC` | `W/tau-track/.lake/packages/TauCeti/TauCeti` | TauCeti `0ebf08ec8a` (1 Dec 2026) |
| `ML` | `W/tau-track/.lake/packages/mathlib/Mathlib` | the pinned Mathlib; the octo database is v4.37.0-rc1 |
| `LP` | `l-functions-and-physics/notes` | local `main` `264df4f`, one commit ahead of origin |
| `MSF` | the `morley-smith-formal` repository | `origin/main` `71ccaa7`, read by `git grep` and `ls-tree` only |

## The six items, numbered as in the brief

1. **The triangle.** `SL₂(ℤ)\ℍ`, with corners `i` (`ℤ[i]`, `E_i`), `ρ` (`ℤ[ρ]`, `E_ρ`) and the cusp.
2. **Klein and Belyi.** `{3, N} = X(N)`, and dessins.
3. **Integers as area plus corner defects.** The genus, the valence and dimension formulas, Eichler's mass, `H(3)`,
   `H(4)`, volumes.
4. **The corners decide the twists by `−3` and `−4`.** The inert side is Gross 1987; the split side is Gross–Zagier.
5. **Binary polyhedral groups, McKay, and the 24s.**
6. **Stability as minimal energy.** Montgomery, CKMRV, Voronoi cells.

**Status words.**
- **explicit:** the corpus names the link.
- **implicit:** the mathematics is present but the corner reading is not stated.
- **missing:** absent. Every absence claim lists its searches in the appendix.

---

## 0. Terminology and corrections to make before the exposition

1. **The area of the triangle.**
   - The hyperbolic triangle with angles `π/2, π/3, 0` (vertices `i, ρ, ∞`) has area `π − π/2 − π/3 = π/6`, not
     `π/3`. This is the `(2,3,∞)` triangle. As a reflection orbifold it is `PGL₂(ℤ)\ℍ`: lattices up to rotation
     and reflection.
   - `SL₂(ℤ)\ℍ` (lattices up to rotation only) has area `π/3`. It is two `(2,3,∞)` triangles glued along their
     edges, or equally the standard domain (vertices `ρ, ρ+1, ∞`, angles `π/3, π/3, 0`) with its sides glued.
   - The same slip appears in three places:
     - `W/scripts/numerics/volumes/polyhedral_corners.py:7`: "X_0(p) is triangulated by mu = p + 1 copies of the
       modular triangle (angles pi/2, pi/3, 0); its hyperbolic area is (pi/3)(p + 1)";
     - VOLUMES §12.1 (`W/docs/VOLUMES-PACKAGE.md:609–611`);
     - the brief's item 1.
   - Correct form: `X₀(p)` is tiled by `p + 1` copies of the fundamental domain, which is `2(p + 1)` copies of the
     `(2,3,∞)` triangle.
   - The faces of the regular map `{3, N}` (`F = μ/3`) are not modular triangles. Each face is centred at an image
     of `ρ` and made of six `(2,3,∞)` triangles: for `N = 5`, `20 × 6 = 120 = 2μ`.
   - The corpus's own Lean already has the correct picture: `mem_fd_iff_triangle` (`TT/Siegel/FundamentalDomain.lean`)
     states `𝒟 = Δ ∪ σ₁(Δ)`, the fundamental domain as two triangles (ROADMAP S30(b), `W/docs/ROADMAP.md:139`).
   - None of this changes any integer that was asserted.
2. **"Elliptic point".** This is the standard term (Shimura; Diamond–Shurman; TauCeti's `EllipticPoints.lean`).
   `W/docs/DICTIONARY.md:355` calls it "old" in favour of "orbifold point". Both terms are correct; "cone point"
   is the orbifold-theoretic one. The exposition should keep "elliptic point", because Gross–Zagier and Γ₀(N)
   genus formulas use it.
3. **"Klein" has three unrelated senses in the corpus.**
   - Klein's icosahedron (item 2): `LP` note 05, VOLUMES §12.1, and "Klein's tetrahedral invariant" in 1.116.
   - The Klein quadric / Klein duality (Plücker): STRUCTURES 1.250–1.253 and 1.304–1.307, `kleinIso37`
     (`W/docs/RANK-AND-GENUS.md:150`), and the tunnell-bocherer paper (line 457).
   - The Klein four-group: `LP` note 09:194, Mathlib `IsKleinFour`.
   - Only the first belongs to this theory.
4. **"Voronoi".** In `W/docs/DICTIONARY.md:349–351` and in S45 it means Voronoi's perfect and eutactic forms. In
   item 6 it means Voronoi cells. These are different objects, though they are linked: perfect forms are maxima
   of Hermite's invariant, and `A₂` is both the unique perfect binary form and the lattice with the hexagonal cell.
5. **Four groups of order 24, 48 or 120, which must not be identified.**
   - The full symmetry groups (reflections included) of the tetrahedron, octahedron and icosahedron are
     `S₄`, `S₄ × C₂` and `A₅ × C₂`.
   - The binary groups `2T ≅ SL₂(𝔽₃)`, `2O` and `2I ≅ SL₂(𝔽₅)` have the same orders 24, 48, 120 and are not
     isomorphic to them. Both are extensions of the rotation group by `C₂`: by reflections (split) and by `−1`
     (central, non-split).
   - VOLUMES §12.1 (line 607) reads the owner's 24, 48, 120 as the full symmetry groups. §12.4 (line 650 ff.)
     reads them as the binary groups. The exposition must say they are equal as numbers only.
   - Bolza's automorphism group `GL₂(𝔽₃)` (order 48; STRUCTURES 1.67–1.73) is a third double cover of `S₄`. It is
     not `2O`. Bolza is octahedral through `PGL₂(𝔽₃) ≅ S₄` only (`W/docs/S73-PLAN.md:2587`, which is correct).
6. **Two normalisations of the mass.**
   - `Σ 1/|O_i^×| = (p − 1)/24`: MassFormula's `unitCount`, and VOLUMES line 208.
   - `Σ 1/w_i = (p − 1)/12` with `w_i = |O_i^×|/2`: the brief, 1.324, VOLUMES §12.2, and RANK-AND-GENUS:152.
   - The corner defects `½` and `⅔` are `1 − 1/w` for `w = 2, 3`. State the normalisation once.
7. **Pham's polyhedron is not this triangulation.** `μ₄ ∗ μ₄ ∗ μ₄` (12 vertices, 48 edges, 64 faces; `LP` note 19
   and S42:31) is a join complex for the Fermat quartic, not a tiling by the modular triangle.
8. **The fourth curve is CM, not corners.** The fourth curve `Γ_i` on `E_i × E_i` is a CM phenomenon: every CM
   point gives `NS` rank 4. What is special to the corner is that the extra endomorphism is an automorphism
   (degree 1).

---

## A. Entry point: the four curves and the L-functions notes

### A1. The four curves on `E_i × E_i`
- **(a) Where.**
  - `W/docs/S43-PROGRESS.md:14–60`, key fact "four curves give everything".
  - Lean `TT/S43/Subtori.lean:145` `integralHodgeConjectureFor_EiEi`.
  - `TT/S51/ProductIntersection.lean`.
- **(b) What.** `E×0`, `0×E`, `Δ` and `Γ_i` span `NS(E_i × E_i)` over `ℤ`.
- **(c) Items.** 1 and 4.
  - `Γ_i` is the graph of multiplication by `i`, the generator of the stabiliser `⟨S⟩` of the corner `i`, of
    order 4 in `SL₂(ℤ)`.
  - The orthogonal complement is the transcendental lattice `T(E_i × E_i) = ⟨2⟩²`, which is twice the square
    lattice `ℤ[i]` (Shioda–Mitani 1974; stated `[memory]` at `W/docs/S73-PLAN.md:2304` and STRUCTURES:2000, 3300).
    For `E_ρ × E_ρ` it is `A₂`, that is `ℤ[ρ]` with `2|z|²` (determinant 3; checked in part 5 of
    `polyhedral_corners.py`, VOLUMES §12.7).
  - So the surface built from the four curves carries the corner's lattice as its transcendental part.
  - Hayashida–Nishi (`S73-PLAN.md:2300–2303`): `E × E` with CM by the maximal order of `ℚ(√−m)` contains a smooth
    genus-2 curve iff `m ∉ {1, 3, 7, 15}`. The corners `m = 1, 3` are among the exceptions.
- **(d) Status.** Implicit. The corner is never named in S43; the Shioda–Mitani line is `[memory]`, not Lean.
- **(e) Classical.** Shioda–Mitani 1974; Hayashida–Nishi 1965.

### A2. The central object `L(H²(E_i × E_i))`
- **(a) Where.**
  - `TT/S62/IdealSum.lean:298` `LH2Gauss_eq` and `:317` `tate_EiEi_ideals`.
  - `W/docs/CENTRAL-OBJECT.md:330–362`.
  - `TT/S41/GaussianFlux.lean`: the Epstein zeta of `ℤ[i]` is `4ζ_{ℚ(i)}(s)`.
- **(b) What.** `L(H²/ℚ(i))` as a sum over ideals. The factor 4 is `|μ₄| = |ℤ[i]^×|`.
- **(c) Items.** 3 and 4. The 4 is the order of the corner's stabiliser (the `w = 2` of the brief's normalisation,
  doubled). `E*(i, s) = 4ζ(s)L(s, χ₋₄)` is the same 4 (C1 below).
- **(d) Status.** Implicit.
- **(e) Classical.** Dedekind zeta of `ℚ(i)`; the Hecke character of `E_i`.

### A3. The four-curve identities on the BSD curves
- **(a) Where.** `W/docs/CS-FOUR-CURVES-BSD.md:19–20`.
- **(b) What.** The BSD curves (`End = ℤ`) sit on rung `ρ = 3` of `E × E`, one below `E_i` (`ρ = 4` over `ℚ(i)`).
- **(c) Items.** 4.
  - The corner enters these curves not through `E × E` but through Gross / Gross–Zagier at `D = −3, −4`
    (section G).
  - The exposition can say that `E_i` is the corner itself, and that a BSD curve of prime level meets that corner
    as a supersingular class or as an elliptic point.
- **(d) Status.** Missing as a stated link.
- **(e) Classical.** Gross 1987; Gross–Zagier 1986.

### A4. Both corners together: `ℚ(ζ₁₂)` and `E_i × E_ρ`
- **(a) Where.**
  - S67 (memory note "E_i×E_ρ rank 2").
  - `TT/Zeta12/`.
  - `LP` note 09:194: `Gal(ℚ(ζ₁₂)/ℚ)` as the Klein four-group.
  - `W/docs/S51-SOURCES.md:203–210`, Rouse–Webb Lemma 12.
- **(b) What.**
  - `ℚ(ζ₁₂)` is the compositum of the two corner fields.
  - Eta quotients exist only in weights divisible by 12, 6, 4 or 2 "according to the elliptic points".
  - `η(z)²η(pz)² ∈ M₂` for `p ≡ 11 (mod 12)`.
- **(c) Items.** 3 and 4. The following are equivalent: `p ≡ 11 (12)`; `ε₂(Γ₀(p)) = ε₃(Γ₀(p)) = 0`; both corners
  are supersingular classes mod `p` (`j = 0` and `1728` both supersingular); no Heegner point at an elliptic point.
- **(d) Status.** Explicit for Rouse–Webb (elliptic points named); implicit for the equivalence.
- **(e) Classical.** Rouse–Webb Lemma 12; Deuring's supersingularity criterion.

### A5. `LP` note 01, twelve tones (`LP/01-twelve-tones/twelve-tones.tex`)
- **(a) Where.** Lines 21–33 (section "The modular group and its two elliptic points"), 126, 188, 190 and 192.
- **(b) What.**
  - `i` is fixed by `S` (order 4) and `ρ` by `ST` (order 6).
  - The amalgam `ℤ/4 ∗_{ℤ/2} ℤ/6`.
  - `SL₂(ℤ)^{ab} = ℤ/12`.
  - `χ = 1/4 + 1/6 − 1/2 = −1/12 = ζ(−1)` (Harder).
  - The valence corner weights `½` and `⅓` make 12 the least cusp weight.
- **(c) Items.** 1 and 3, fully. Item 5 through `ℤ/12`, which is where η's 24th roots come from (section J).
- **(d) Status.** Explicit. Lean `TT/Tones/` (`Tones/Pitch.lean:129` `card_units`); public MSF `tau-track/Tones`.
- **(e) Classical.** Serre, *Cours*, Ch. VII; Harder's Gauss–Bonnet.

### A6. `LP` note 02, characters and waves
- **(b) What.** The square and hexagonal lattices; Madelung sums `−4(1 − 2^{1−s})ζ(s)L(s, χ₋₄)`.
- **(c) Items.** 1 and 6. The two corner lattices as crystals.
- **(d) Status.** Implicit (no corner language).
- **(e) Classical.** Epstein zeta at CM points.

### A7. `LP` note 05, the golden ratio (`LP/05-golden-ratio/golden-ratio.tex`)
- **(a) Where.** Lines 88–97 (section "Level five: the icosahedron"), 67 and 125–128.
- **(b) What.**
  - `PSL(2, ℤ/5) ≅ A₅`.
  - `X(5)` has 12 cusps, 30 images of `i` and 20 of `ρ`; `12 − 30 + 20 = 2`.
  - Cusps are vertices, images of `i` are edge midpoints, images of `ρ` are face centres.
  - `2I ↔ E₈` (McKay).
  - The golden geodesic passes through `i`.
- **(c) Items.** 2, 3 and 5.
- **(d) Status.** Explicit. Klein's picture is stated with the corners. The only Euler-formula instance in the
  public notes.
- **(e) Classical.** Klein 1884; McKay 1980.

### A8. `LP` note 06, the number-theoretic standard model
- **(a) Where.** Lines 99 and 126–134.
- **(b) What.** `ℤ[ρ]` as the colour root lattice; the six units as the stabiliser of `ρ`; CM by `ℤ[ω]` on
  `y² + y = x³ − 7` (27a).
- **(c) Items.** 1 and 5.
- **(d) Status.** Explicit (stabiliser named).
- **(e) Classical.** The `A₂` root system; CM curves of conductor 27.

### A9. `LP` note 08 and the public ModularSystole
- **(a) Where.**
  - `LP` note 08, lines 108 and 206.
  - `MSF:MorleySmithFormal/ModularSystole/Challenge.lean`: `dist_I_of_re_im`, `tanh_dist_I_of_re_im`.
- **(b) What.** `tanh d(i, ρ) = 1/2`, the side of the triangle from `i` to `ρ`; the shortest closed geodesic is
  `4 log φ`.
- **(c) Items.** 1. The edge of the triangle between the two corners.
- **(d) Status.** Explicit, in Lean (public).
- **(e) Classical.** Hyperbolic trigonometry of the `(2,3,∞)` triangle.

### A10. `LP` note 10, spheres (`LP/10-spheres/spheres.tex`)
- **(a) Where.** Lines 180–200.
- **(b) What.**
  - The 24 Hurwitz units form `SL(2, 𝔽₃)`, "the modular group reduced modulo 3", with `S ↦ i` and
    `T ↦ ½(−1−i+j+k)`.
  - Its abelianisation is `ℤ/3`, which links to note 01's twelve characters.
  - The units are the `D₄` roots, the vertices of the 24-cell.
  - Klein's forms `Φ, Ψ, X` (degrees 6, 8, 12) with `X² = Ψ³ − 108Φ⁴`; Molien series `(1+t¹²)/((1−t⁶)(1−t⁸))`.
  - Invariant counts equal the number of newforms of level 2.
- **(c) Items.** 1, 5 and 6.
  - The relation `X² = Ψ³ − 108Φ⁴` is the `E₆` Kleinian singularity `ℂ²/2T` (degrees 24 = 24 = 24). That is the
    McKay `E₆` link, present but unnamed.
- **(d) Status.** Explicit for `SL₂(𝔽₃)` and the 24-cell; implicit for McKay `E₆`.
- **(e) Classical.** Hurwitz 1919; Klein; Eichler and Jacquet–Langlands; McKay.

### A11. `LP` note 12, lattice divergence
- **(a) Where.** Lines 63–81.
- **(b) What.** Square and hexagonal bases; `S = 2(2/√3 − 1)` least over the orbit of `ρ`.
- **(c) Items.** 6.
- **(d) Status.** Explicit.
- **(e) Classical.** Hermite's constant `γ₂ = 2/√3`.

### A12. `LP` note 14, lattice stability, with the public EllipticStationarity
- **(a) Where.**
  - `LP/14-lattice-stability/lattice-stability.tex`, lines 16–19, 101–110 (section "Stationarity and stability at
    the elliptic points"), 156–161, 184–196 and 232–236.
  - `MSF:MorleySmithFormal/EllipticStationarity/Challenge.lean`: `S_smul_I`, `ST_smul_rho`,
    `fderiv_eq_zero_at_I/rho`, `hessian_isotropic_of_rot120_inv`, `hessian_diagonal_invariant_at_I`.
- **(b) What.**
  - Every `SL₂(ℤ)`-invariant energy is stationary at both corners.
  - The Hessian is isotropic at `ρ`.
  - Montgomery.
  - `D₄`, `E₈`, `E₈ ⊕ E₈`, Leech.
  - CKMRV, with `D₄` conjectured.
- **(c) Items.** 1 and 6, fully.
- **(d) Status.** Explicit, Lean (public).
- **(e) Classical.** Montgomery 1988; CKMRV 2022; Cohn–Kumar 2007.

### A13. `LP` notes 15, 17 and 18
- **Note 15.** The hexagonal lattice wins for a single species (item 6, explicit).
- **Note 17.**
  - What: the lemniscatic `E_i`, and Hurwitz's `G₄ = ϖ⁴/15`.
  - Item 1: the period of the corner curve.
  - Status: implicit.
- **Note 18.**
  - What: lines 82–86 give `E₆(i) = 0` and `Δ(i) = E₄(i)³/1728`.
  - Item 3: forced corner zeros.
  - Status: explicit.

### A14. `LP` note 19, Fermat motives
- Pham's join. Not this triangulation (correction 7).

---

## B. The triangle itself (item 1)

### B1. Lean: the `(2,3,∞)` reflection group
- **(a) Where.** `TT/Orbifold/Triangle.lean` (6a7733d, 17 Nov). Public MSF `tau-track/Orbifold`.
- **(b) What.**
  - The reflections `refl₁, refl₂, refl₃`, with `σ₁σ₂ = S` and `σ₁σ₃ = T`.
  - `triangleCoxeterMatrix` (2,3,∞), `isLiftable_reflections`, `triangleAction`, `exists_triangleAction_eq_smul`.
- **(c) Items.** 1. This is the triangle with mirror sides, i.e. `PGL₂(ℤ)` (correction 1).
- **(d) Status.** Explicit, Lean.
- **(e) Classical.** `PGL₂(ℤ) ≅` the `(2,3,∞)` Coxeter group.

### B2. Covering by the triangle
- **(a) Where.** `TT/Siegel/FundamentalDomain.lean`: `exists_triangleAction_mem_triangle`, `mem_fd_iff_triangle`.
  Roadmap row S30(b) at `W/docs/ROADMAP.md:139`.
- **(b) What.** Every point is moved into the triangle. Faithfulness is open.
- **(c) Items.** 1.
- **(d) Status.** Explicit, half done.

### B3. The weighted Hopf flow and the lattice flow
- **(a) Where.** `TT/Orbifold/WeightedHopf.lean` (`E₄_cube_ne_E₆_sq`, `j_eq_j_iff`); STRUCTURES 1.49 at
  `W/docs/STRUCTURES.md:1334–1344`.
- **(b) What.** The exceptional fibres sit over `i` (order 2) and `ρ` (order 3), and `SL₂(ℤ)\SL₂(ℝ)` is
  `S³ ∖ trefoil`.
- **(c) Items.** 1 and 5. The spherical `(2,3,r)` triangles give `S³/Γ` with `Γ` binary polyhedral: ROADMAP S30(h),
  "first part done".
- **(d) Status.** Explicit.
- **(e) Classical.** Milnor/Quillen; Ghys (ICM 2006); the Poincaré sphere `S³/2I`.

### B4. The area and the Siegel volume
- **(a) Where.**
  - `TT/Siegel/Volume.lean:191` `siegelVolume_one : siegelVolume 1 = π / 3`; `:196`, `:201` for genus 2 and 3.
  - `TT/Siegel/Dickson.lean:475` `siegelVolume_eq_tamagawa_group`.
  - `W/docs/CENTRAL-OBJECT.md` (Harder's `χ(Sp_{2g}(ℤ)) = ∏ζ(1−2j)`).
- **(b) What.**
  - Area `π/3`, as Siegel's `∏ ζ(2k)` formula.
  - VOLUMES §12.2 quotes `ζ(2)` for `vol(SL₂(ℝ)/SL₂(ℤ))`. The two normalisations differ by the measure on
    `SO(2)`; the exposition must fix one.
- **(c) Items.** 1 and 3.
- **(d) Status.** Explicit, Lean.
- **(e) Classical.** Siegel 1936; Harder's Gauss–Bonnet.

### B5. TauCeti's Fuchsian package
- **(a) Where.**
  - `TC/Analysis/Complex/Fuchsian/Compactification/{Signature, EulerCharacteristic, RiemannHurwitz, OrbifoldDefect, LevelOne}.lean`.
  - `TC/.../LevelOne/Signature.lean`: signature `(0; 2, 3; 1)`, `genus_compactifiedQuotient`.
  - `LevelOne/Basic.lean`: covolume `π/3`, `covolume_eq_pi_div_three_iff`.
  - `TC/GroupTheory/TriangleGroup/Signatures.lean:134–158`: `orbifoldEulerChar_def`, `_pos_iff`, `_eq_zero_iff`,
    `_neg_iff`.
  - `TC/Analysis/Complex/Fuchsian/LevelOne/TriangleGroup.lean` (per ROADMAP S30, scan of 17 Nov): the triangle
    `ρ, i, ∞` with its angles, and `PSL(2, ℤ) ≅ Δ(3, 2, ∞)` by Poincaré's polygon theorem.
- **(b) What.**
  - `χ = 2 − 2g`.
  - Covolume `= 2π ×` signature defect.
  - Riemann–Hurwitz in the form `two_mul_genus_compactifiedQuotient_sub_two_eq_index_mul_add_interior_add_cusps`.
- **(c) Items.** 1 and 3. Gauss–Bonnet for Fuchsian groups is in the library.
- **(d) Status.** Explicit in TauCeti; not cited by the corpus. ROADMAP S30(c) says "to be taken from TauCeti".
- **(e) Classical.** Gauss–Bonnet; Riemann–Hurwitz; Poincaré's signature.

### B6. The two charts on one space
- **(a) Where.** `W/docs/TAMAGAWA-DICTIONARY.md` §7, lines 92–118.
- **(b) What.**
  - `SL₂(ℤ)\ℍ` is "a sphere with a cusp and cone points of orders 2 (at `i`) and 3 (at `ρ`)", with area `π/3` and
    `χ = −1/12`.
  - The cusp is Dedekind's `𝔾_m` (Tate's curve). The CM centre `iI_g` is the other chart, with `Aut = μ₄ ≀ S_g`.
- **(c) Items.** 1 and 3. It is already a two-corner picture: the cusp is degenerate, the corner `i` most
  symmetric.
- **(d) Status.** Explicit. The `ρ` corner is mentioned only as `6^g g!` (§5, line 75).
- **(e) Classical.** Tate's curve; Mumford; Siegel's `Φ`.

### B7. Dictionary, physics links, and Noether
- **(a) Where.**
  - `W/docs/DICTIONARY.md:355–360`.
  - `W/docs/PHYSICS-LINKS.md:516` (A29: C1 cone points with uniformisers `q^{1/2}`, `q^{1/3}`; C5 Noether; C6
    energy levels as `H(n)`).
  - `TT/SiegelNoether/NoetherOrbifold.lean:201, 211` `angMomI_S`, `angMomRho_ST`.
  - `W/docs/ROUTES.md:18–20`: the two elliptic points as one of four kinds of object.
- **(c) Items.** 1, 3 and 6.
- **(d) Status.** Explicit.

---

## C. The corners as values: forced zeros and `L(0, χ)` (items 3 and 4)

### C1. Zeros of `E₄` and `E₆`, and `L(0, χ)` at the corners
- **(a) Where.**
  - `TT/Zeros/Eisenstein.lean:135` `E₄_eq_zero_iff` (zero exactly on `SL₂(ℤ)·ρ`) and `:162` `E₆_eq_zero_iff`
    (exactly on `SL₂(ℤ)·i`); `valence_aux_four/six`.
  - `TT/Zeros/EisensteinValues.lean:81` `LFunction_chiFour_zero : chiFour.LFunction 0 = 1/2`;
    `:146` `LFunction_chiThree_zero = 1/3`; `:102` `completedEisenstein_I`; `:181` `completedEisenstein_ρ`.
  - `TT/Zeros/RealEisenstein.lean:129` `realEisenstein_I`.
  - `W/docs/PROOF-OUTLINES.md:2150–2158`.
  - ROADMAP S21 and S27 (lines 130, 136).
- **(b) What.**
  - `E*(i, s) = 4ζ(s)L(s, χ₋₄)` and `E*(ρ, s) = 6(√3/2)^s ζ(s)L(s, χ₋₃)`.
  - `L(0, χ₋₄) = 1/2` and `L(0, χ₋₃) = 1/3`: the corner weights.
- **(c) Items.** 3.
  - `L(0, χ_D) = 2h/w = H(|D|)` for `h = 1` is the corner weight `1/e_P`.
  - `1/2` and `1/3` are the valence weights and also `H(4)` and `H(3)`.
- **(d) Status.** Explicit (values at "the two elliptic points" are named in PROOF-OUTLINES:2154). The identity
  "value of `E*` at the corner = Hurwitz class number = valence weight" is not stated as one line.
- **(e) Classical.** The Dirichlet class number formula; Kronecker's limit formula.

### C2. TauCeti: the valence formula and the forced zeros
- **(a) Where.**
  - `TC/.../LevelOne/ValenceFormula.lean`: `valence_formula`, `TauCeti.ModularForm.valence_formula_weighted`
    (weights `1/e_P`).
  - `TC/.../Norm/Valence.lean`: general level, weight `2/|Stab_Γ P|`.
  - `TC/NumberTheory/ModularForms/EllipticPoints.lean`: `apply_I_eq_zero_of_not_dvd`, `apply_ρ_eq_zero_of_not_dvd`;
    `E₄_ρ`.
  - `TC/.../LevelOne/JInputs.lean:186, 191`: `j_ρ = 0`, `j_I = 1728`.
  - `TC/NumberTheory/HurwitzClassNumber.lean`: `hurwitzClassNumber_three = 1/3`, `_four = 1/2`.
  - Mathlib: `ModularForm.dimension_level_one` and `levelOne_weight_four_rank_one` (`ML/NumberTheory/ModularForms/LevelOne/DimensionFormula.lean:206`).
- **(c) Items.** 3, completely, at level one.
- **(d) Status.** Explicit in the libraries. Cited by ROADMAP S21 and S56; not by 1.324.
- **(e) Classical.** The `k/12` valence formula (Serre, Ch. VII).

### C3. The fourfold symmetry of the Gaussian theta
- **(a) Where.** `TT/S42/GaussTheta.lean:117` `gaussTheta_eq_zero`; `W/docs/S42-PROGRESS.md:20, 657, 1016`.
- **(b) What.** `θ_n = 0` unless `4 ∣ n`, "the fourfold symmetry `α ↦ iα`"; `E₄(i)³ = 1728Δ(i)`.
- **(c) Items.** 3. The stabiliser of the corner forces vanishing, just as `E_k(i) = 0` unless `4 ∣ k`.
- **(d) Status.** Implicit. The symmetry is named; the corner is not.

### C4. Supersingular reductions at the corners
- **(a) Where.**
  - `TT/S56/CMZeros.lean:88, 91` (`j_ρ`, `j_I`), `:108` `cm_zero_rho` (`p ≡ 2 (3)`), `:117` `cm_zero_I`
    (`p ≡ 3 (4)`); `W/docs/S56-PROGRESS.md:452–458`.
  - S55: `S55/EisensteinSupersingular.lean` and `ValenceLine.lean`; `W/docs/S55-PROGRESS.md:104–120`.
- **(b) What.** For inert `p`: `E_{p−1}(corner) = 0`, the Frobenius trace of the corner curve is 0, and the `p`-th
  eta-quotient coefficient is 0.
- **(c) Items.** 4, inert side, at the level of `j`. The corner reduces to a supersingular point exactly when `p`
  is inert.
- **(d) Status.** Explicit. S56 itself records that supersingularity has no definition in Lean.
- **(e) Classical.** Deuring's criterion; Deligne–Serre (`E_{p−1}` as Hasse invariant).

### C5. Hurwitz class numbers and Chowla–Selberg
- **(a) Where.**
  - `TT/S73/ChowlaSelbergGamma.lean:177` `LFunction_χK_zero`; `:275` `chowlaSelberg_gamma`.
  - STRUCTURES 1.88 (line 2735).
  - `TT/Hub/HurwitzGeneral.lean:231` `weight_mul_index`.
  - `TT/S73/HurwitzEichler` `hurwitzClassNumber_of_fundamental`.
  - STRUCTURES 1.110 (`Hub/HurwitzTower`, line 3360).
  - 1.291 (line 9219): `E_k` at a CM point is an Epstein zeta.
- **(b) What.** `L(0, χ_K) = 2h/w` for every imaginary quadratic `K`. The roots of unity of `ℚ(i)` and `ℚ(√−3)`
  cancel the unit index.
- **(c) Items.** 3. The corner weights are the `w = 4, 6` cases of a uniform formula.
- **(d) Status.** Implicit.
- **(e) Classical.** The class number formula; Chowla–Selberg 1967.

---

## D. The most stable configuration (item 6)

### D1. The systole on the triangle
- **(a) Where.**
  - `TT/S44/Systole/` (Basic, Convexity, Epstein, Extrema, Maximum, Saddle, Split, Squeeze).
  - `Maximum.lean:67` `sys_eq_two_div_sqrt_three_iff`.
  - `Epstein.lean:161, 215, 224` `tendsto_sys_rpow_mul_realEisenstein(_rho/_I)`.
  - `W/docs/S45-PROGRESS.md:62–64`.
  - Public MSF `tau-track/Systole`.
- **(b) What.**
  - The maximum is exactly on the orbit of `ρ`, and `i` is a saddle.
  - The minimal vectors are tied: 6 at `ρ`, 4 at `i`.
  - In the script `systole_critical.py`: "orbifold count `5/6`, coarse count 2".
- **(c) Items.** 6 and 3.
  - `5/6 = 2 − ½ − ⅔` is the orbifold Euler characteristic of the compactified `X(1)`.
  - The Morse count is `ρ` (max, weight ⅓) − `i` (saddle, weight ½) + cusp. This is Gauss–Bonnet read through
    Morse theory.
- **(d) Status.** Explicit (script for the count; Lean for the extrema).
- **(e) Classical.** Hermite `γ₂ = 2/√3`; Voronoi's perfect forms; orbifold Morse theory.

### D2. Montgomery and Deligne
- **(a) Where.**
  - STRUCTURES 1.156–1.167 (5097, 5291, 5358; 5384 cites CKMRV as "could parallel").
  - `TT/Szpiro/MontgomeryBoxes.lean:937` `montgomeryThetaMinimal`, `:942` `epsteinMinimalAtRho`, `:948`
    `im_pow_six_mul_norm_discriminant_max`.
  - `Szpiro/Montgomery.lean:101`; MontgomeryLattice; MontgomeryDeligne `stableFaltingsHeight_E27Q_minimal`.
  - Public `MSF:tau-track/TauTrack/HexagonalMinimum/Challenge.lean`: `theta_minimal`, `epstein_minimal`,
    `discriminant_max`.
- **(b) What.**
  - Montgomery's theorem: an 85-box exact cover, fully proved.
  - Epstein minimality at `ρ`.
  - `y⁶|Δ|` is maximal at `ρ`.
  - Deligne's minimal Faltings height at `j = 0`.
- **(c) Items.** 6, fully, in dimension 2.
- **(d) Status.** Explicit, Lean, public.
- **(e) Classical.** Montgomery 1988; Rankin, Cassels, Ennola, Diananda; Deligne (Faltings height).

### D3. The extremal-energies roadmap
- **(a) Where.** `tauceti-roadmaps/drafts/ExtremalLatticeEnergies/README.md`, lines 355, 383 and
  493.
- **(b) What.**
  - Layer 4 is the universal optimality of `A₂` (Cohn–Kumar 2007).
  - §5.4 is the local universal optimality of `A₂`, `D₄`, `E₈`, `Λ₂₄`.
  - Convention 5 covers orbifold points.
- **(c) Items.** 6. A roadmap only.
- **(d) Status.** Explicit, as a plan.
- **(e) Classical.** CKMRV 2022; Cohn–Kumar 2007.

### D4. Bolza (genus 2)
- **(a) Where.** STRUCTURES 1.67–1.78 (2197–2221); S45:207 (Jenni); S73-PLAN 2587–2823.
- **(b) What.** Bolza maximises the genus-2 systole. Its stabiliser is `GL₂(𝔽₃)` and it is octahedral via
  `PGL₂(𝔽₃) ≅ S₄`.
- **(c) Items.** 6 and 5, in genus 2. Bolza plays the role of `ρ` one genus up. Correction 5 applies: it is not
  `2O`.
- **(d) Status.** Explicit.
- **(e) Classical.** Bolza 1887; Jenni 1984; Schmutz.

### D5. What is absent
- Voronoi cells, the 24-cell as a Voronoi cell, and universal optimality (Viazovska) have no Lean anywhere.
  Searches are in the appendix.

---

## E. Frames, the Hurwitz order, and the binary groups (item 5)

### E1. Frames at the corners
- **(a) Where.**
  - STRUCTURES 1.17–1.21 (261–332).
  - `TT/Hub/FrameCount.lean:225` `card_framesSL`; `Hub/CayleyFrame` (stabiliser lemma); `Hub/HexFrames`.
  - `W/docs/CS-FRAMES.md:1581` (elliptic point of `Γ₀(3)`).
- **(b) What.** `SL₂(ℤ)` frames around `i`, counted by Eisenstein coefficients; the hexagonal frame at `ρ`.
- **(c) Items.** 1 and 5. The stabilisers of the corners as finite automorphism groups `μ₄ ≀ S_g`, `μ₆ ≀ S_g`
  (`TAMAGAWA-DICTIONARY.md:68–80`; `Hub/UnitaryCount.lean` `ncard_unitary`).
- **(d) Status.** Explicit.
- **(e) Classical.** Beauville's Gaussian lattices; Kronecker.

### E2. The Hurwitz order and `|𝒪^×| = 24`
- **(a) Where.**
  - STRUCTURES 1.209–1.219 (7263–7702); 1.215 at 7501–7536.
  - `TT/S73/HurwitzCount.lean:170` `card_units : Nat.card hurwitz.toSubmonoid.units = 24`; `:217`
    `card_stabilizer` (`w = 6, 4, 2`); `:267` `card_emb_mul_w`.
  - `S73/HurwitzEichler`.
  - 1.216: Gauss's `r₃` by Venkov.
  - Public MSF `tau-track/HurwitzQuaternions`.
- **(b) What.** `#Emb(O_D, 𝒪) = 12(1 − χ₈(D))H(|D|)`.
- **(c) Items.** 5 and 3. In the corpus's words (line 7534), "The `24 = |𝒪ˣ|` and the `w` of `O_D` cancel into the
  `12` and the `1/w` weights". The corners `D = −3, −4` are the stabilisers of order 6 and 4.
- **(d) Status.** Explicit, Lean.
- **(e) Classical.** Eichler 1955; Venkov 1929.

### E3. Pall's count and Klein's tetrahedral invariant
- **(a) Where.** STRUCTURES 1.116 (3608–3644); `TT/S73/RotationAverage.lean`; public MSF
  `HurwitzQuaternions/PallCount`.
- **(b) What.** "The rotation average is Klein's tetrahedral invariant"; the tetrahedral group from the right
  units. Line 3644 credits "Klein for the invariants of `T`".
- **(c) Items.** 5 and 2. Klein's polyhedral invariants enter through `2T`.
- **(d) Status.** Explicit.
- **(e) Classical.** Klein 1884; Pall; Hurwitz.

### E4. `E₈` as a Hurwitz module
- **(a) Where.** `TT/Hub/E8Hurwitz.lean`: `e8Hurwitz`, `e8Quat_isometry`, `e8HurwitzFrame_mul_inv`
  (`E₈ = 𝒪e₁ ⊕ 𝒪e₂`), `e8Biq_*`.
- **(b) What.** The Hurwitz order acts on `E₈` by isometries on its units.
- **(c) Items.** 5. `2T` acts on `E₈`. This is not the icosian construction of `E₈` (from `2I` over `ℤ[φ]`); the
  two should be distinguished in the exposition.
- **(d) Status.** Explicit for `2T` on `E₈`. Icosians are missing (no `icosian` in TauTrack, TauCeti or Mathlib).
- **(e) Classical.** Quebbemann; Conway–Sloane Ch. 8 (icosians).

### E5. TauCeti's binary and polyhedral groups
- **(a) Where.**
  - `TC/RepresentationTheory/SU2/{BinaryTetrahedral, BinaryOctahedral, BinaryIcosahedral}.lean`: orders 24, 48,
    120; `mem_binaryTetrahedralSubgroup_iff_exists_int` (the Hurwitz units).
  - `TC/GroupTheory/TriangleGroup/Polyhedral.lean`: `tetrahedralRep`, `octahedralRep`, and `natCard_*` for
    `(2,3,3)`, `(2,3,4)`, `(2,3,5)` of orders 12, 24, 60.
  - `TC/LinearAlgebra/Matrix/SpecialLinearGroup/ZMod/Three.lean`: `natCard_sl2_zmod_three = 24`, centre of
    order 2, no subgroup of order 12, `Q₈` inside.
  - `TC/NumberTheory/Quaternion/Order/Hurwitz.lean` (`hurwitzOrder`).
  - McKay appears only in docstrings: `TC/.../Quiver/Preprojective/Signless/Affine/E.lean` and
    `RootSystem/AffineDynkinType/Basic.lean`.
- **(c) Items.** 5 and 2.
- **(d) Status.** Explicit in TauCeti; the corpus does not cite these files. Missing in TauCeti:
  - `2T ≅ SL₂(𝔽₃)` (`BinaryTetrahedral.lean` has no `SL`/`SpecialLinearGroup` reference);
  - `PSL₂(ℤ/N) ≅ (2,3,N)` for `N = 3, 4, 5` (`TriangleGroup/` uses `ZMod` only as cyclic groups);
  - McKay as a theorem.
- **(e) Classical.** Klein; Coxeter; McKay 1980.

### E6. Leech, `K₁₂`, Coxeter–Todd
- **(a) Where.** `TT/Hub/{LeechFrame, K12Theta}`; memory notes on frames and `f₂ = η(2z)³η(6z)³` (frame `2³6³` in
  `Co₀`).
- **(c) Items.** 5 and 6. The Leech lattice's 24 (section J). The Eisenstein (`ℤ[ρ]`) structures on `K₁₂` and
  Leech are hexagonal-corner structures.
- **(d) Status.** Implicit.

---

## F. Volumes, masses and genus (item 3)

### F1. Eichler's mass formula in Lean
- **(a) Where.**
  - `TT/MassFormula/` (61 modules).
  - `complete{p}_unconditional` for `p ∈ {11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197}`:
    `Nat.card LeftClass = h ∧ Σᶠ 1/unitCount = (p − 1)/24`.
  - `UniformComplete.lean:117` `complete_unconditional`.
  - `ConstantTerm` `mass_eq_of_count`, by `(1/24)(E₂(z) − N·E₂(Nz))`.
- **(c) Items.** 3 and 5. The 1/24 here is the constant term of `E₂` (section J).
- **(d) Status.** Explicit for the mass. The corner decomposition `h = mass + ½ + ⅔` is missing in Lean.
- **(e) Classical.** Eichler 1938/1955; Deuring.

### F2. The Serre-tree Euler characteristic
- **(a) Where.** `W/docs/VOLUMES-PACKAGE.md:206–209`, 216–220 (Mazur component group `num((p − 1)/12)`) and
  339–342 (the Eisenstein vector `(1/w_i)`; `Σ e_i(D)/w_i = 2h(D)/u_D`).
- **(b) What.** `χ(Γ) = (1 − ℓ)Σ 1/#O_i^×`, "a value of `ζ` at −1, as Harder's theorem predicts".
- **(c) Items.** 3. Line 342 is the uniform corner identity: `e_i(D)` concentrates on the corner class for
  `D = −3, −4`.
- **(d) Status.** Explicit, numeric/hand. Line 207 flags the count as "to be checked against Serre".
- **(e) Classical.** Serre, *Trees*; Harder; Mazur 1977.

### F3. The corner decomposition at 389
- **(a) Where.** `W/docs/RANK-AND-GENUS.md:150–153`; STRUCTURES 1.309 (9681).
- **(b) What.** `h = 33`, mass `97/3`, with 32 classes of `w = 1` and one of `w = 3`. 1.309 says it is "the value
  of Eichler's mass formula, computed, not the formula".
- **(c) Items.** 3. `33 = 97/3 + 2/3`: the corner formula with only `ρ` inert (`389 ≡ 2 (3)`, `≡ 1 (4)`).
- **(d) Status.** Implicit.

### F4. The genus of `X₀(N)`
- **(a) Where.**
  - TauCeti `TC/NumberTheory/ModularForms/CongruenceSubgroups/Elliptic/Gamma/Zero.lean`:
    `card_orderTwoElliptic_Gamma0(_eq_prod)`, `card_orderThreeElliptic_Gamma0(_eq_prod)`,
    `gamma0OrderTwoEllipticEquiv`.
  - `Cusp/Count.lean`: `card_cuspOrbit_Gamma0`, `card_cuspOrbit_Gamma0_of_prime = 2`.
  - `Gamma0_prime_index = p + 1`.
  - Riemann–Hurwitz (B5).
  - `TC/.../EisensteinSeries/WeightTwo/Prime.lean` `finrank_weight_two_Gamma0_prime`: `dim M₂ = dim S₂ + 1`.
- **(c) Items.** 3.
- **(d) Status.** Every ingredient is explicit in TauCeti, and so is the assembled formula
  `g = 1 + μ/12 − ε₂/4 − ε₃/3 − ε∞/2`: `twelve_mul_genus_compactifiedQuotient_Gamma0_add`, with the `Γ₁` and `Γ(N)`
  versions, in `TC/Analysis/Complex/ModularForms/CongruenceSubgroups/Genus.lean`.
  - Correction, 16 Dec 2026, from lane `deep/corners-integers`: the first listing covered only
    `NumberTheory/ModularForms`.
  - The lane derives the prime-level formula independently from Gauss–Bonnet (`genus_X0_prime`).
  - Still missing in general: `dim S₂(Γ₀(N)) = g`. It is proved only at `N = 11`.
- **(e) Classical.** Shimura, *Arithmetic theory*, Prop. 1.40; Diamond–Shurman Thm 3.1.1.

### F5. Euler characteristics and masses as one principle
- **(a) Where.** `W/docs/TAMAGAWA-DICTIONARY.md` §5 (lines 66–80), §7 (101–104); `TT/Hub/UnitaryCount.lean`.
- **(b) What.** `1/w_K` as a `1/#Aut` weight; Siegel's mass formula as `τ(SO) = 2`.
- **(c) Items.** 3.
- **(d) Status.** Explicit (principle). Not tied to the corner defects.
- **(e) Classical.** Siegel 1935; Weil; Tamagawa.

---

## G. Gross and Gross–Zagier at the corners (item 4)

### G1. Inert corners: Gross's formula at `D = −3` and `D = −4`
- **(a) Where.**
  - `TT/GrossPrime/SmallD.lean`: `grossProp64_neg_four`, `grossProp64_neg_three`.
    `thetaKConstTerm_neg_four = 1/4` and `_neg_three = 1/6` (`T = −B_{1,χ_D}/2`), `grossTraceInterior_eq_zero_of_le`,
    `tf_box`.
  - Per level: `Q11GrossSmall` (`D = −4`: `e = (2, 0)`; `D = −3`: `e = (0, 2)`), `Q17GrossSmall` (−3),
    `Q19GrossSmall` (−4), `Q67GrossSmall` (−4), `Q89GrossSmall` (−3, `e = (2,0,…,0)`), `Q113GrossSmall` (−3).
    Names: `emb{N}_neg_*`, `prop64_{N}_neg_*`, `gross_formula_{N}_neg_*`, `central_values_ne_zero_{N}_neg_*`.
- **(b) What.** Gross's Prop. 6.4 for the corner discriminants, unconditional. In every instance the Gross point
  sits on one class with `e = 2`, which is the corner class. `Σψ_i e_i ≠ 0`, so `L(f, 1)L(f ⊗ χ_D, 1) ≠ 0`.
- **(c) Items.** 4 (inert side, non-vanishing direction) and 3. `T = 1/4, 1/6` is `h/w_K`, the corner weight
  again.
  - Coverage check (by hand): of the eight GrossPrime levels 11, 17, 19, 67, 73, 89, 109 and 113, the inert corners
    are 11 (both), 17 (ρ), 19 (i), 67 (i), 89 (ρ) and 113 (ρ). At 73 and 109 neither corner is inert. So
    GrossPrime covers every inert corner at its levels.
- **(d) Status.** Implicit. The files never say "corner"; 1.324 does not cite them. The vanishing direction (sign
  `−1` curves at 43, 53, 89a, 163 and 197) is missing in Lean. The 89 instance treats the rank-0 form only.
- **Reconcile.** 1.324 "Open" (`STRUCTURES.md:10339–10340`) says the `D = −3, −4` cases "need Gross's formula with
  `u_D = 3, 2`. The corpus states it for `u = 1`." The per-level formula with `u = 2, 3` is already in Lean (above).
  - What may be missing is a uniform statement, or the connection to `RankTwoTwist/Rule.lean`.
    `GrossTwistCertificate` takes Gross's outputs as fields and allows any fundamental `D` prime to `N`.
  - `RANK-THREE.md:193` says the same for the rank-three hypothesis: "The statement covers them".
  - The Open line should be narrowed.
- **(e) Classical.** Gross 1987, Prop. 6.4 and Prop. 11.2; Sturm 1987.

### G2. Split corner: the elliptic point of `X₀(37)`
- **(a) Where.**
  - STRUCTURES 1.211 (`W/docs/STRUCTURES.md:7356–7390`).
  - `TT/Heegner/{Level37Tables, Level37Forms, Level37Identities, Level37}.lean`: `Level37.lean:703`
    `tendsto_XY37_e2`, `phiF_e2`; `Heegner/CMPoints`.
  - `W/docs/CS-GROSS-ZAGIER-G1.md:190–202`; `W/docs/S79-HEEGNER-PLAN.md:245`; `W/docs/S78-THREADS.md:224–225`.
- **(b) What.**
  - At `e₂ = (−6 + i)/37`, the root of `[37, 12, 1]` fixed by `(−6, −1; 37, 6) ∈ Γ₀(37)`, `φ(e₂) = 0` and
    `(x, y) → (1, −1) = −2P` on 37a1.
  - It is non-torsion, as predicted: `ord L(37a) + ord L(37a^{−4}) = 1 + 0 < 3`.
  - The value is a limit. CS-GZ-G1 §7 states the clean form "coordinate functions meromorphic on `ℍ`, values at
    `e₂` are the limits" as not yet raised.
- **(c) Items.** 4, split side: a Lean instance at the square corner.
- **(d) Status.** Explicit as a Heegner point at an elliptic point. 1.211:7389 says "the same handles every Heegner
  point at an elliptic point". 1.324 and VOLUMES §12.3 do not cite it, and 1.324 lists the split side as open.
- **(e) Classical.** Gross–Zagier 1986; Birch's Heegner points at elliptic points.

### G3. The rank rules and the hub
- **(a) Where.**
  - STRUCTURES 1.322, 1.323 (`ord = [p split] + 2[t_D = 0]`), 1.324 (line 10319) and 1.325 (10348).
  - `W/docs/RANK-TWO.md`, `RANK-THREE.md:193`.
  - `TT/RankTwoTwist/Rule.lean` (`GrossTwistCertificate`, `weakBSD_of_grossTwistCertificate`); `TT/RankThree/`.
- **(c) Items.** 4. The corners are the `D = −3, −4` rows.
- **(d) Status.** Explicit in the documents; numerical for the corners.
  - VOLUMES §12.3 has 12 inert cases and 58 split cases.
  - Split torsion cases: 229, 277, 797 and 811 (rank-1 curves with a rank-2 twist); 389, 433, 571, 643, 709 and 997
    (rank 2); 5077a1 at both corners.

---

## H. Klein, Belyi and `j` (item 2; VOLUMES §12.1 and §12.6)

### H1. The regular maps `{3, N}`
- **(a) Where.**
  - `W/docs/VOLUMES-PACKAGE.md:593–618`, with the `{3, N}` table at 597–605.
  - `W/scripts/numerics/volumes/polyhedral_corners.py`, part 1: `V − E + F = 2 − 2g` asserted for `N ≤ 12`.
  - `LP` note 05 (A7).
- **(c) Items.** 2.
- **(d) Status.** Explicit, numerical; Lean missing.
  - TauCeti has the polyhedral triangle groups and `LevelThreeLine` (`TC/AlgebraicGeometry/ModularCurve/LevelThreeLine.lean`:
    a degree-12 cover of the `j`-line, `natDegree_levelThreeRelation = 12`, `finrank_levelThreeRing = 12`). That
    is `X(3) → X(1)`, the tetrahedral case.
  - The Klein quartic (`TC/AlgebraicGeometry/Curves/PlaneCurve/KleinQuartic.lean`,
    `TC/FieldTheory/FunctionField/PlaneCurve/KleinQuartic.lean`; genus 3; Hurwitz `84(g − 1)`).
  - Not assembled: `Γ(N)\ℍ* ≅ {3, N}`.
- **(e) Classical.** Klein 1878/1884.

### H2. Belyi
- **(a) Where.** `TC/FieldTheory/Minpoly/BelyiReduction.lean`: Belyi's degree reduction (critical values carried
  into `F`).
- **(c) Items.** 2.
- **(d) Status.** Explicit in TauCeti, first half only; not cited by the corpus. The VOLUMES §12.1 sentence on
  dessins is a citation.
- **(e) Classical.** Belyi 1979; Grothendieck's *Esquisse*.

### H3. The triangle group `(4, 6, 12)` for `C₁₂`
- **(a) Where.** STRUCTURES 1.7 (line 104).
- **(b) What.** `C₁₂` is uniformised by the triangle group `(4, 6, 12)`, with trace field `ℚ(√3)`.
- **(c) Items.** 2. Another Belyi/triangle curve; its 4 and 6 are the corner stabiliser orders of note 01.
- **(d) Status.** Explicit (triangle group). The corner link is implicit.
- **(e) Classical.** Takeuchi's arithmetic triangle groups.

### H4. `j`, moonshine, and Ogg's primes
- **(a) Where.** `W/docs/VOLUMES-PACKAGE.md:669–704`; `polyhedral_corners.py`, part 4; STRUCTURES 1.324 addendum;
  1.321.
- **(b) What.**
  - `j` is the triangle function, with branch values `0, 1728, ∞`.
  - `j = θ_{E₈}³/Δ` and `744 = 3·240 + 24`.
  - Ogg's 15 primes as genus 0 of `X₀(p)/w_p`, with `ν = h(−4p) + h(−p)[p ≡ 3 (4)]`.
  - The singular modulus at `−163` (Gross–Zagier 1985).
- **(c) Items.** 2, 3 and 5.
- **(d) Status.** Explicit, numerical (asserted for `p < 200`).
  - Lean has `j_ρ` and `j_I` (TauCeti and `S56/CMZeros`).
  - `j` as a Schwarz triangle map is missing.
- **(e) Classical.** Schwarz; Ogg 1974; Conway–Norton 1979; Borcherds 1992; Gross–Zagier 1985.

---

## J. The 24s: same number or same mathematics?

| Occurrence | Source of the 24 | Verdict |
|---|---|---|
| `χ(SL₂(ℤ)) = −1/12 = ζ(−1)` (note 01:190) | Gauss–Bonnet with the corner terms `1/4 + 1/6 − 1/2` | the base constant |
| `SL₂(ℤ)^{ab} = ℤ/12` (note 01:126, 188) | the amalgam `ℤ/4 ∗_{ℤ/2} ℤ/6` of the two corner stabilisers | genuinely the corners |
| η's 24th-root multiplier; `Δ = η²⁴`; weight 12 | `q^{1/24}`, with `1/24 = −ζ(−1)/2`; `η′/η = (2πi/24)E₂`; the metaplectic abelianisation `ℤ/24` | the same constant |
| Eichler's mass `(p − 1)/24` | constant term of `E₂` (MassFormula/ConstantTerm, `(1/24)(E₂(z) − pE₂(pz))`); `= −ζ(−1)(p − 1)/2` (VOLUMES:208) | the same constant, in the corpus's own proof |
| `744 = 3·240 + 24` (VOLUMES §12.6) | the constant term of `1/Δ = q⁻¹∏(1 − qⁿ)^{−24}` | the same constant |
| `dim Λ₂₄ = 24` | `θ_Λ` has weight 12, the least weight where `M_k` has a cusp form to cancel roots; 12 comes from the corner weights in the valence formula | genuine, through the valence formula |
| `|2T| = |𝒪_H^×| = 24` | `2T ≅ SL₂(𝔽₃) = SL₂(ℤ)/Γ(3)`, so 24 is the index `[SL₂(ℤ) : Γ(3)]`; equal to the mass denominator through Eichler's formula at `p = 2` (one class) | equal by a theorem at one prime, not by a group identity |
| `|S₄| = 24` (full tetrahedral group, octahedral rotations) | Klein's maps | numerically equal only (correction 5) |
| 24 Hurwitz units as `D₄` roots / the 24-cell | the same set as `2T` | identical to `2T`, not to `ζ(−1)` |
| `|μ₄| · |μ₆| = 24` | the corner stabiliser orders | numerical; `lcm = 12` is the meaningful product |

**Verdict on VOLUMES:659.** "The '24' of Eichler's mass … is the order of `2T`" is true only at `p = 2`, through
Eichler's formula with one class. For general `p` the 24 is `−2/ζ(−1)`, the `E₂` constant, which is the corpus's own
proof. The exposition should say: the mass formula at `p = 2` identifies `|2T|` with `−2/ζ(−1)`.

---

## L1. Existing explicit links (each quote at most one line)

1. `LP/01-twelve-tones/twelve-tones.tex:190`: "The same orders give its Euler characteristic
   $\frac14+\frac16-\frac12 = -\frac1{12}$, which equals $\zeta(-1)$."
2. `LP/01-twelve-tones/twelve-tones.tex:192`: "in the valence formula the two elliptic points contribute $\frac12$
   and $\frac13$".
3. `LP/05-golden-ratio/golden-ratio.tex:94`: "it is a sphere tiled as an icosahedron: the cusps are the vertices,
   the images of $i$ the edge midpoints".
4. `LP/05-golden-ratio/golden-ratio.tex:127`: "the binary icosahedral group, corresponds to the Dynkin diagram of
   $E_8$ under McKay's correspondence".
5. `LP/10-spheres/spheres.tex:184`: "The units are the group $\SL(2,\mathbb F_3)$, the modular group reduced modulo 3".
6. `LP/10-spheres/spheres.tex:186`: "As vectors, the units are the roots of a root system of type $D_4$, the vertices of
   the 24-cell."
7. `LP/14-lattice-stability/lattice-stability.tex:161`: "with equality if and only if $z$ lies in the
   $\SL(2,\Z)$-orbit of $\rho$ (Montgomery".
8. `W/docs/STRUCTURES.md:1336`: "The quotient is the orbifold with cone points of orders 2 and 3."
9. `W/docs/STRUCTURES.md:7389`: "the same handles every Heegner point at an elliptic point."
10. `W/docs/STRUCTURES.md:7534`: "The `24 = |𝒪ˣ|` and the `w` of `O_D` cancel into the `12` and the `1/w` weights".
11. `W/docs/STRUCTURES.md:3644`: "Klein for the invariants of `T`".
12. `W/docs/VOLUMES-PACKAGE.md:208`: "so `χ(Γ)` is a value of `ζ` at −1, as Harder's theorem predicts."
13. `W/docs/S51-SOURCES.md:206–207`: "exist only for `k` divisible by 12, 6, 4 or 2, according to the elliptic points".
14. `W/docs/S56-PROGRESS.md:456–457`: "The vanishing at the elliptic points is TauCeti's".
15. `W/docs/S45-PROGRESS.md:63`: "orbifold count `5/6`, coarse count `2`".
16. `W/docs/RANK-THREE.md:193`: "The corners of 1.324 are the cases `D = −3, −4` of the same hypothesis."
17. `W/docs/TAMAGAWA-DICTIONARY.md:102`: "a sphere with a cusp and cone points of orders 2 (at `i`) and 3 (at `ρ`)".
18. `W/docs/PROOF-OUTLINES.md:2154`: "the values of `E*` at the two elliptic points are the Epstein zeta functions".
19. Lean anchors, by name:
    - `Orbifold/Triangle.triangleCoxeterMatrix`;
    - `Zeros/Eisenstein.E₄_eq_zero_iff` and `.E₆_eq_zero_iff`;
    - `Zeros/EisensteinValues.LFunction_chiFour_zero` and `.LFunction_chiThree_zero`;
    - `S44/Systole/Maximum.sys_eq_two_div_sqrt_three_iff`;
    - `Szpiro/MontgomeryBoxes.montgomeryThetaMinimal`;
    - `S56/CMZeros.cm_zero_rho` and `.cm_zero_I`;
    - `S73/HurwitzCount.card_units`;
    - `MassFormula/UniformComplete.complete_unconditional`;
    - `GrossPrime/SmallD.grossProp64_neg_three` and `_neg_four`;
    - `Heegner/Level37.tendsto_XY37_e2`;
    - public `EllipticStationarity`, `ModularSystole` and `HexagonalMinimum` challenges.

## L2. The most valuable gaps, ranked

1. **The corner reading of the four curves.**
   - What is missing: one paragraph that makes A1 the entry point. `Γ_i` is the graph of the corner automorphism;
     `T(E_i × E_i) = 2·ℤ[i]` and `T(E_ρ × E_ρ) = 2·A₂` (Shioda–Mitani).
   - The BSD curves meet the corner through Gross (inert) or an elliptic point (split).
   - This is the owner's requested start, and every ingredient exists.
2. **Cite what is already in Lean in 1.324 and VOLUMES §12.**
   - 1.211 is a split-corner instance at 37.
   - GrossPrime/SmallD and the six `Q*GrossSmall` files are inert-corner instances.
   - Narrow 1.324's Open "u = 1" line accordingly.
3. **The genus formula for `Γ₀(N)` in Lean.**
   - Done: TauCeti has the assembled formula (F4, corrected), and lane `deep/corners-integers` adds the corner form at
     prime level, `genus_X0_prime`.
   - Open: `dim S₂ = g` in general, by way of `finrank_weight_two_Gamma0_prime`.
4. **`h = mass + ½[p ≡ 3 (4)] + ⅔[p ≡ 2 (3)]` in Lean at the 13 MassFormula levels.**
   - A corollary of `complete{p}_unconditional` plus the unit counts.
   - A uniform version follows from the embedding numbers `Σe_i(D)/w_i = 2h(D)/u_D` (VOLUMES:339–342) at
     `D = −3, −4`.
5. **Split-corner torsion instances.** 389 (`D = −4`) first, then 433, 229 and 277, by 1.211's method (CM value as a
   limit, plus subresultant elimination). Plus the statement CS-GZ-G1 §7 asks for: the coordinates are meromorphic
   at `e₂`.
6. **The vanishing inert side** at 43, 53, 89a, 163 and 197: `ψ_E(corner) = 0` from the Brandt tables already in
   `TernarySplit/`.
7. **`2T ≅ SL₂(𝔽₃)` and `PSL₂(ℤ/N) ≅ (2,3,N)` for `N = 3, 4, 5` in Lean.** This is note 10's and note 05's
   statements, and the Klein bridge from item 1 to items 2 and 5.
8. **Terminology fixes** (section 0): the area `π/6` versus `π/3`; "24, 48, 120" as two different families of groups;
   VOLUMES:659.
9. **McKay `E₆` for note 10's relation `X² = Ψ³ − 108Φ⁴`.** A statement-level link: the `E₆` singularity `ℂ²/2T`.
10. **Voronoi cells and the 24-cell; icosians to `E₈`; universal optimality.** These are the farthest from the corpus.
    Keep them as classical citations (D3 roadmap).

## L3. Candidate Lean statements, each checked

Libraries checked for each statement: Mathlib (octo, mathlib database v4.37.0-rc1, plus grep of `ML`), TauCeti
(grep of `TC`) and TauTrack (grep of `TT`).

1. **Valence formula with corner weights.**
   - Statement: `ord_∞ f + ½ ord_i f + ⅓ ord_ρ f + Σ' ord_P f = k/12`.
   - Mathlib: none. Octo's top hits are `dimension_level_one` and `levelOne_weight_four_rank_one`.
   - TauCeti: **exists** (`TauCeti.ModularForm.valence_formula_weighted`, `LevelOne/ValenceFormula.lean`; general
     level in `Norm/Valence.lean`).
   - TauTrack: helpers only (`Zeros/Eisenstein.valence_aux_four/six`; `S55/ValenceLine` on the λ-line).
   - Action: cite it, do not reprove. Optional corollary: `S_k(SL₂(ℤ)) = 0` for `k < 12` read off the weights.
2. **The genus of `X₀(N)` as Euler's formula.**
   - Statement: `genus (compactifiedQuotient Γ₀(N)) = 1 + μ₀(N)/12 − ε₂/4 − ε₃/3 − ε∞/2`. The prime case is
     `(p + 1)/12 − ε₂/4 − ε₃/3`.
   - Mathlib: none (octo: "genus of the modular curve X_0(N)…", top hit `instFiniteIndexGamma0` at distance 0.88).
   - TauCeti: ingredients only. Grep `theorem [^ ]*genus` in `TC/NumberTheory/ModularForms` and
     `TC/Analysis/Complex/Fuchsian` found only the general Riemann–Hurwitz and level-one results.
   - TauTrack: none.
   - Feasible from `two_mul_genus_…_index_mul_add_interior_add_cusps`, `card_order{Two,Three}Elliptic_Gamma0`,
     `card_cuspOrbit_Gamma0` and `Gamma0_prime_index`.
3. **Class number as mass plus corners, per level.**
   - Statement: `Nat.card LeftClass_p = (p − 1)/12 + ½[p ≡ 3 (4)] + ⅔[p ≡ 2 (3)]`, and `= genus X₀(p) + 1`.
   - Mathlib: none (octo "Eichler mass formula…": no relevant hit).
   - TauCeti: none (grep `massFormula|eichlerMass|mass formula`: only étale and orthogonal-group masses).
   - TauTrack: none (grep `\(p - 1\) / 12 \+|eichlerClassNumber|classNumber_eq_mass_add`: no hits; MassFormula grep
     `1 / 2|1/2|2 / 3|corner|elliptic`: only unrelated lines in ResidueAlgebra and ConstantTerm).
   - Feasible per level from `complete{p}_unconditional` by `decide`/`norm_num`.
4. **Heegner point at the elliptic point is torsion, `p = 389` (`D = −4`).**
   - Statement: for `e₂ ∈ ℍ` fixed by an order-4 element of `Γ₀(389)`, `φ_{389a1}(e₂)` is a torsion point (as a
     limit of the coordinates, as in `tendsto_XY37_e2`). Then 433, 229 and 277, with `D` taken from the script
     output.
   - Mathlib: none.
   - TauCeti: none. It has the elliptic points of `Γ₀(N)` (`gamma0OrderTwoEllipticEquiv`), not Heegner values.
   - TauTrack: only the 37 instance (non-torsion). `BSDLadder/Rank389` exists for the curve.
   - Caveat: unlike 37, 389a1's modular parametrisation needs `q`-expansions to a Sturm bound of about 65, so the
     elimination is larger.
5. **`2T ≅ SL₂(𝔽₃)`, Hurwitz units mod 3.**
   - Mathlib: none (octo "binary tetrahedral group…": only `QuaternionGroup`).
   - TauCeti: separate halves (`BinaryTetrahedral.lean`; `ZMod/Three.lean` `natCard_sl2_zmod_three = 24`); no iso.
   - TauTrack: none.
   - Feasible: reduce `hurwitzOrder` mod 3, show injectivity on units, compare cardinalities.
6. **`PSL₂(ℤ/N) ≅ TriangleGroup 2 3 N` for `N = 3, 4, 5`** (Klein; note 05).
   - Mathlib: none (octo "PSL(2, ZMod 5) … A5": only `isoPSLOfAlgClosed`).
   - TauCeti: the triangle groups have orders 12, 24, 60, but no map to `SL(2, ZMod N)`. Grep of `TC/GroupTheory/TriangleGroup/`
     for `ZMod` found only the cyclic and dihedral uses.
   - TauTrack: none.
   - Feasible: a surjection `S ↦ x`, `ST ↦ y`, then orders.
7. **The Euler formula for `{3, N}` as a statement about `Γ(N)`.**
   - Statement: `ε∞(Γ(N)) − ε₂ + ε₃ = 2 − 2g(X(N))`, where the counts are `μ/N`, `μ/2`, `μ/3`.
   - Mathlib: none.
   - TauCeti: `Elliptic/Gamma/Basic.lean` and `One.lean` count elliptic points of `Γ(N)` and `Γ₁(N)` (zero for
     `N ≥ 2` and `N ≥ 4`). Riemann–Hurwitz is present.
   - Caveat: "images of `i`" here are edge midpoints, not elliptic points of `Γ(N)`, since `Γ(N)` is torsion-free for
     `N ≥ 2` up to `±1`. The statement must count orbits of `SL₂(ℤ)·i` modulo `Γ(N)`.
8. **The inert corner vanishes for sign `−1`.**
   - Statement: at 43, 53, 163 and 197, `ψ_E(corner class) = 0`.
   - Mathlib and TauCeti: none.
   - TauTrack: the Brandt eigenvectors are in `TernarySplit/`; the corner statement is absent (no "corner" in
     `GrossPrime/`).
9. **Not candidates now** (absent everywhere, and large): the McKay correspondence; icosians `≅ E₈`; universal
   optimality; Voronoi cells.
   - Grep of `ML` and `TC` for `PlatonicSolid|platonic`, `24-cell|Icosian`, `universallyOptimal|Viazovska|SpherePacking`:
     no hits.
   - Octo "McKay correspondence…" and "E8 … universally optimal": only `RootDatum`, `CoxeterMatrix.Group` and
     Cartan matrices.
   - TauTrack grep `-i icosian`: no hits.

---

## Appendix: searches behind the absence claims (16 Dec 2026)

**Octo** (`octo search query -k 5 --scope mathlib`, mathlib database v4.37.0-rc1; reranker unavailable, so results
are vector-ranked). No relevant declaration was found for any of these queries:
- "genus of the modular curve X_0(N) in terms of index, elliptic points and cusps";
- "Eichler mass formula sum of inverse unit group orders…";
- "McKay correspondence binary polyhedral groups and affine Dynkin diagrams";
- "PSL(2, ZMod 5) is isomorphic to the alternating group A5";
- "E8 lattice is universally optimal / sphere packing in dimension 8";
- "binary tetrahedral group of order 24 units of Hurwitz quaternions".

The query "valence formula … weights at i and rho" returned the Mathlib level-one dimension formula only. The local
octo database for TauTrack is not installed, so TauTrack and TauCeti were searched by grep.

**Grep (`grep -rn -E`), by path:**
- `ML` and `TC`:
  - `massFormula|eichlerMass|mass formula`;
  - `PlatonicSolid|platonic`;
  - `24-cell|Icosian`;
  - `universallyOptimal|Viazovska|SpherePacking`;
  - `Montgomery`. The TauCeti hits are unrelated (Montgomery curves, Lie groups).
- `TC/NumberTheory/ModularForms` and `TC/Analysis/Complex/Fuchsian`: `theorem [^ ]*genus`.
- `TC`, `ML` and `TT`, filtered for `≃|equiv|alternating|perm|binary`: `SL\(2, ZMod (3|4|5)\)|SpecialLinearGroup \(Fin 2\) \(ZMod (3|4|5)\)`.
  The only hit is `sl2ZModThreeQuaternionEquiv` (a `Q₈` embedding).
- `TC/GroupTheory/TriangleGroup/`: `ZMod` (FreeProduct, Cyclic and Dihedral only).
- `TC/RepresentationTheory/SU2/BinaryTetrahedral.lean`: `SL\(2, ZMod|SpecialLinearGroup` (no hits).
- `TT` and `TC`: `\(p - 1\) / 12 \+|eichlerClassNumber|classNumber_eq_mass_add` (no hits).
- `TT/MassFormula`: `1 / 2|1/2|2 / 3|corner|elliptic` (unrelated hits only).
- `TT`, case-insensitive: `icosian` (no hits).
- `collatz-l-functions` (md, tex, lean, py):
  `elliptic point|valence formula|orbifold|icosahed|octahed|tetrahed|Klein|mass formula|Eichler|Hurwitz order|binary (tetra|octa|icosa)|24-cell|McKay|Montgomery|Viazovska|Voronoi|corner|hurwitz class|hexagonal lattice|Belyi|dessin|Gauss.Bonnet|genus of X`.
  No hits.

**Not read, by rule:** the owner's personal vault, `docs/private/OWNER-WORDS.md`, and commit `4d2d69f`'s content.
