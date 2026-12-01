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

## A CM test case inside our family: `y³ = x⁴ + 1`

`scripts/numerics/zeta12_picard_curve.py` (exact point counts, every prime `5 ≤ p < 200`) shows that
`Jac(C₀)`, with `C₀ : y³ = x⁴ + 1`, is a twist of `E_ρ` (`y² = x³ − 1`) times a surface with the traces
of two copies of a quartic twist of `E_i`. Geometrically, `Jac(C₀) ~ E_ρ × E_i²`.

Laga–Shnidman (arXiv:2312.12965) prove that the Ceresa cycle of `C₀`, the case `t = 0` of
`y³ = x⁴ + 2tx² + 1`, is torsion. In general the cycle is torsion exactly when a point on
`y² = x³ + 1` is torsion. So this curve is a natural check on the framework, with the opposite
outcome to `M`. The pieces of `∧³H¹(Jac C₀)` that the Ceresa class sees should carry **no** forced
zero. We can compute their root numbers with the local-constant machinery once the twists are pinned
down.

Related, for orientation:
- Qiu–Zhang (Tunisian J. Math. 2024): the Gross–Schoen cycle vanishes when `(H¹(C)^{⊗3})^{Aut C} = 0`.
  That is an invariant count of exactly the kind our permutation models make.
- Lilienfeldt–Shnidman, "Experiments with Ceresa classes of cyclic Fermat quotients": a
  computational study consistent with Beilinson–Bloch.
- Bloch (Crelle 350, 1984): the Ceresa cycle of the Fermat quartic, where Beilinson–Bloch began.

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

## What can be done now, and what would need bringing up to speed

1. **Definable now: `Δ_GKS` in Lean, at the level of cycles.** For a curve `C` over a field with a
   rational point `e`:
   - the seven pieces are pushforwards of the fundamental cycle of `C` along closed immersions
     `C → C³`;
   - `Z` is their pushforward along a morphism `C³ → X`, using TauCeti's `Chow.cyclesMap`.

   This is a definitional layer with no claim of non-triviality. Small.
2. **Feasible in our models: the class of `Δ_GKS` vanishes in `H⁴(C³)`.** In the Künneth model
   `H*(C)^{⊗3}`, the class of each partial diagonal is a sum of Künneth components. The alternating
   sum kills every component (Gross–Schoen's computation). This is the same style as the S47 and S51
   model computations: honest about being a model, since the libraries have no cycle class map.
3. **Not near-term in Lean: non-triviality of `Z`.** It needs either heights of cycles or an
   Abel–Jacobi map, and both are research-scale library projects. The realistic route keeps
   Yuan–Zhang–Zhang as a named input and certifies the two analytic facts outside Lean:
   - `L′(M, 2) ≠ 0`, by interval arithmetic on the series (we have `5.6857` as a float);
   - `L(288, 1) ≠ 0` and `L(32a2, 1) ≠ 0`, exactly by modular symbols (the eigenform-testing route).
4. **Modular curves.** The construction uses `X₀(864)` and its parametrisations, which nobody has in
   Lean. Alternative curves with maps to both `E_i` and `E_ρ` avoid modular curves:
   - Fermat curves `F₁₂ → F₃, F₄`;
   - the Picard curve above, whose Jacobian is already `~ E_ρ × E_i²`.

   For those, though, the height formula of Yuan–Zhang–Zhang does not apply as stated.

## Recommendation (not agreed)

- **C2a:** define `Δ_GKS` and `Z` in Lean, and prove the Künneth-model vanishing of the class
  (items 1–2).
- **C2b:** the Picard test case. Compute the twists and the root numbers of the `∧³H¹(Jac C₀)` pieces
  with `MixedSignLocal`'s machinery, and check that the piece the Ceresa class sees has no forced
  zero, as Laga–Shnidman's torsion result requires. This is a test of the framework against a
  proved theorem.
- **C2c:** rigorous `L′(M, 2) ≠ 0` by interval arithmetic, with Yuan–Zhang–Zhang as the named input.

Items 3 and 4 are where the libraries would need bringing up to speed: cycle class maps, heights,
modular parametrisations. These are not batch-sized.

## Sources

- J. Laga, A. Shnidman, *Ceresa cycles of bielliptic Picard curves*, arXiv:2312.12965.
- C. Qiu, W. Zhang, *Vanishing results in Chow groups for the modified diagonal cycles*, Tunis. J. Math.
  6 (2024), arXiv:2209.09736.
- A. Beauville, C. Schoen, *A non-hyperelliptic curve with torsion Ceresa cycle modulo algebraic
  equivalence*, arXiv:2106.08390.
- D. Lilienfeldt, A. Shnidman, *Experiments with Ceresa classes of cyclic Fermat quotients*,
  arXiv:2112.00520.
- S. Bloch, *Algebraic cycles and values of L-functions*, J. reine angew. Math. 350 (1984), 94–108.
- B. Gross, S. Kudla, Compositio 81 (1992); B. Gross, C. Schoen, Ann. Inst. Fourier 45 (1995);
  X. Yuan, S. Zhang, W. Zhang (preprint); D. Prasad, Compositio 75 (1990).
- *Non-vanishing of Ceresa and Gross–Kudla–Schoen cycles associated to modular curves*,
  arXiv:2407.20998 (not yet read).
