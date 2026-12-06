# Zeta, positivity and Tate: consolidation note (from a Gemini discussion, 6 Dec 2026)

The owner passed this note on from a discussion with Gemini, an AI model that read part of the repository. It is a
suggestion list, not a verified audit: check every claim against the files before acting on it. Input for ROADMAP S75
(`docs/ZETA-TATE-CONSOLIDATION.md`).

---

# Zeta, Positivity & Tate Consolidation Plan (for Claude)

**Objective:** Consolidate the repo's scattered zeta functions, local-factor algebras, positivity criteria, and
Tate-conjecture shapes into a small core built on `CauchyDirichlet` / `BigWittVector` / `S73` λ-rings, and make the
real mathematical walls explicit.

## 1. Current baseline (what already exists)

| Area | Proved unconditionally in Lean | Named inputs / modelled | Key files |
|---|---|---|---|
| **Euler-product backbone** | `ArithmeticFunction R` ↔ Bell series ↔ `BigWittVector ⊤ R` ↔ characters of the Hopf algebra Λ ↔ λ-ring `ε(λ_{−X}(z))` | — | `CauchyDirichlet/Bell.lean`, `CauchyDirichlet/Witt.lean`, `Hub/LocalFactors.lean`, `S73/DirichletCoalgebra.lean`, `S73/EulerHopf.lean`, `S73/LambdaWitt.lean` |
| **Local positivity / local RH** | Pencil positivity ⟺ roots on `|α|² = q` in every genus; equivalence with the Hasse bound, Veronese null cone, Siegel index `T_E`, Hodge index on 4 curves; Ramanujan–Petersson criterion; local RH for `η(4z)²η(8z)²`, `η(3z)²η(9z)²`, `η(4z)⁶` | Deligne (general cusp forms), Weissauer (genus-2 non-lifts) | `Hub/RHPencil.lean`, `Hub/RelativePencil.lean`, `Hub/FrobeniusPencil.lean`, `Hub/TemperedPencil.lean`, `Hub/SpinorFactor.lean`, `S62/WeilFrobenius.lean` |
| **Archimedean / spectral positivity** | 2nd Hodge–Riemann on period polynomials; PSD reproducing kernels (`heckeKernel_one`, `heatPl`, `garrettCusp`); `L(Sym² F, σ) > 0` (`σ > k`); `L(f, σ) > 0` for `f(it) > 0` | — | `Haberland/Positivity.lean`, `S62/SpectralPositivity.lean`, `S62/HeatPositivity.lean`, `S62/GarrettPullback.lean`, `S62/TatePole.lean` |
| **Hasse–Weil and modularity** | Finite-field `Z(E/𝔽_q, T)` (TauCeti); Mathlib `WeierstrassCurve.LFunction`; full modularity of `27a3` (all `n`); prime-level modularity of `32a`; `11a1` mod 5; `L(H²(E_i × E_i), s)` glued and continued | General modularity (Wiles/BCDT) for non-CM curves (`11a1`, `37a1`, `389a1`) | TauCeti `AlgebraicGeometry/EllipticCurve/Isogeny/Frobenius/Zeta.lean`, Mathlib `AlgebraicGeometry/EllipticCurve/LFunction.lean`, `S54/Modularity27.lean`, `S54/Modularity32.lean`, `S56/BSD27Two.lean`, `S56/EulerCoeff.lean`, `S55/TorsionCongruence.lean` |
| **Tate's conjecture (shapes)** | Exact pole order at `s = 2` for `E_i × E_i` (3 over ℚ, 4 over ℚ(i)) and `E_ρ × E_ρ` (3 over ℚ, 4 over ℚ(√−3)); ideal-sum forms; λ-ring `H²` and descent; `AllGenera` permutation counts for `E_i^a × E_ρ^b` | Frobenius on `NS` is **modelled** (`frobClass`, `frobClassRho`, `AllGenera`); no étale cohomology or cycle class map | `S62/H2Package.lean`, `S62/TatePole.lean`, `S62/GaloisTate.lean`, `S62/IdealSum.lean`, `Zeta12/TatePoleRho.lean`, `Zeta12/IdealSumRho.lean`, `Zeta12/AllGenera.lean`, `S73/LambdaH2.lean` |

## 2. Étale cohomology vs point counts, λ-rings, Hopf fibrations

- Defining the arithmetic zeta function `ζ_X(s)` does not need étale cohomology. It is a point-count / closed-point
  Euler product, `ζ_X(s) = ∏_{x ∈ |X|} (1 − |κ(x)|^{−s})^{−1} = ∏_p exp(∑_{n ≥ 1} #X(𝔽_{pⁿ}) p^{−ns}/n)`, which sits
  inside `CauchyDirichlet`'s `multiplicativeSubmonoid ≃ ∏_p W(ℚ)` through the ghost / logarithmic-derivative map of
  `Witt.lean` and `LambdaWitt.lean`.
- Étale cohomology is needed for rationality / Grothendieck–Lefschetz (`ζ_X = ∏_i L(H^i_ét, s)^{(−1)^i}`) for general
  smooth projective varieties, and for the cycle class map `CH^k(X) → H^{2k}_ét` in Tate's conjecture.
- The Adams `ψ^k` / pre-λ-ring engine in `S73/ProjectiveK.lean` and `S73/ZetaBridge.lean` governs cellular / Tate
  spaces (`ℙⁿ`, `LG(N, 2N)`), whose arithmetic zeta is a product of shifted Riemann zetas `∏ ζ(s − d_i)`. Topological
  Hopf fibrations and `K(ℂPⁿ)` carry no Galois action or Frobenius traces on `H¹_ét`, so they cannot replace étale
  cohomology for curves of genus ≥ 1 or abelian varieties. The nearest étale-free substitute in TauCeti is the `ℓ`-adic
  Tate module `T_ℓ(E)` (through `End(T_ℓ E)`) plus the Künneth λ-ring of `S73/LambdaH2.lean`.

## 3. Task list (loose plan)

### T1. Formal arithmetic zeta function in `Hub/ArithmeticZeta.lean` (medium)

- Define `arithmeticZeta` as an element of `multiplicativeSubmonoid ℚ` (or `ℤ`) through `Bell.multiplicativeEquiv`
  from (1) a family of finite-field point counts `p ↦ (n ↦ #X(𝔽_{pⁿ}))` via `Witt.oneSeriesEquiv` / ghost components
  (`LambdaWitt.lean`), and/or (2) closed points of a finite-type ℤ-scheme (Verschiebung `V_d [1]` from `Witt.lean`).
- Instantiate: `Spec ℤ ↦ ArithmeticFunction.zeta`; `Spec 𝓞_K ↦ TauCeti.dedekindZetaCoeff K`; `ℙⁿ ↦ ∏_{j=0}^n ζ(s − j)`
  (linking `ProjectiveK.lean`) and `LG(N, 2N) ↦ ∏_S ζ(s − ∑S)` (upgrading the prose remark in
  `S62/LagrangianPoints.lean` to a theorem); for `E/ℚ`, the Hasse–Weil zeta `ζ(E, s) = ζ(s)ζ(s − 1)/L(E, s)` in
  `ArithmeticFunction ℤ`, with Bell series at every good `p` equal to TauCeti's `WeierstrassCurve.zetaFunction`.
- Gain: `riemannZeta`, `dedekindZeta`, `WeierstrassCurve.zetaFunction`, `WeierstrassCurve.LFunction`,
  `LagrangianPoints`, `H2Package` under one Witt-vector / `CauchyDirichlet` API; `ζ_X` becomes an object to
  differentiate (`LogDerivation.lean`, von Mangoldt / point-count trace formula), twist, base-change
  (`LambdaH2.graeffe`) and feed into `RHPencil`.

### T2. All-`n` modularity and Euler-factor edge cases (small)

1. `modularity_32a : ∀ n, E32Q.LFunction n = coeff n eta32Series`, matching `modularity_27a3` in `S56/BSD27Two.lean`
   (ingredients in `S54/Modularity32.lean`, `S56/EulerCoeff.lean`, `S56/RungMultiplicative.lean`).
2. Extend `S56/EulerCoeffCurve.lean` to multiplicative reduction (split / non-split), so `E11Q` gets its bad Euler factor
   at `p = 11` (the note says only good and additive reduction are done).
3. The all-`n` Dirichlet-series gluing for `L(H²(E_ρ × E_ρ), s)` in `Zeta12/TatePoleRho.lean` (the note says it is
   omitted there, lines 34–36, unlike `S62/H2Package.lean`).

### T3. Local Weil RH for every `H^k(Eⁿ)` via `RHPencil` + `S73/LambdaH2` (small)

- Combine `frobenius_rh` (`Hub/RHPencil.lean`) with `lambda_hodge` / `eulerFactor` (`S73/LambdaH2.lean`): if
  `H¹ = [α] + [β]` with `|α|² = |β|² = q`, every root `γ` of `ε(λ_{−X}(λ^k(n · H¹)))` has `|γ|² = q^k`, so its Frobenius
  pencil at weight `q^k` is positive semidefinite (`rh_iff_pencil_nonneg`).
- Gain: subsumes `H2Package`'s `|c(p^e)| ≤ (e+1)p^e`, `WeilFrobenius`'s `localRH_eta32` / `localRH_eta27`, and all
  `E_i^a × E_ρ^b` degrees; an unconditional local Weil RH for powers of elliptic curves from TauCeti's Hasse bound.

### T4. Tate strand: consolidate, and upgrade the Galois action where possible (medium)

1. One reusable theorem `hasPoleOfOrder_cmH2` (given `χ`, a CM cusp form `f` with `f(it) > 0`, and the `H²`
   factorisation) instantiating both `S62/TatePole.lean` (`E_i × E_i`) and `Zeta12/TatePoleRho.lean` (`E_ρ × E_ρ`). Fix
   the open audit item `F7` on `tate_EiEi_rat` (mark the modelled Frobenius action explicitly; `docs/REVIEW-2026-12-04.md`
   around line 188).
2. Probe the `T_ℓ(E)` route: check TauCeti's torsion / Galois-representation API on `WeierstrassCurve` for whether the
   Galois action on `NS(E_i × E_i)` (modelled by `frobClass` in `S62/GaloisTate.lean`) can be derived from the actual
   action of `Gal(ℚ̄/ℚ)` on `End(T_ℓ E_i)` or `E_i[ℓ^∞]`.
- Gain: `TatePole`, `GaloisTate`, `TatePoleRho`, `GaloisRho` as one parameterised package; whether Tate for CM surfaces
  can go from "pole order = rank of modelled invariants" to "pole order = rank of genuine Galois invariants on NS" using
  only elliptic-curve torsion.

### T5. Global positivity / explicit-formula bridge (research, optional)

- A formal statement of Weil's explicit formula and positivity criterion (for `ζ(s)` or `L(Δ, s)`), reusing
  `CauchyDirichlet/LogDerivation.lean` and `LambdaWitt.logDeriv_zeta` (von Mangoldt) for the prime side, calibrated
  against `scripts/numerics/explicit_formula.py` and `docs/WEIL-POSITIVITY-NOTES.md`.

## 4. Gap audit (as the note gives it)

| Gap | Category | Notes |
|---|---|---|
| No `ArithmeticZeta` for schemes | definition | point counts + `BigWittVector` (T1) |
| No full Hasse–Weil `ζ(E, s)` | definition | only `L(E, s)` and finite-field `zetaFunction` exist (T1) |
| `32a` modularity stops at primes; `E_ρ × E_ρ` skips all-`n` gluing; `11a2` missing bad factor at 11 | loose ends | T2 |
| No étale cohomology or cycle class map | library wall (W6) | blocks general Grothendieck–Lefschetz and general Tate; nearest bridge `T_ℓ(E)` (T4.2) |
| Frobenius on NS is modelled (`frobClass`, `AllGenera`) | proof gap | pole order and invariant rank proved independently; joining needs `T_ℓ(E)` or a cycle class map |
| Local RH does not give global RH | fundamental wall | needs an explicit formula (T5) |
| General modularity absent | library wall | non-CM curves take modularity as a named structure field |
| Epstein / spectral zeta ≠ Euler product off `h = 1` | conceptual boundary | only at CM `h = 1` points (`i`, `ρ`) |
| Duplicates and model sprawl | housekeeping | `docs/REVIEW-2026-12-04.md` lines 121–140: `ramanujan_iff_local_rh` vs `saitoKurokawa_rh_cusp`, `cohen_bell` vs `bell_cohenAF`, five models of `ℤ[ρ]` |

Recommended order in the note: T2 → T1 → T3 → T4 → T5 (T5 only if pursuing the global direction).
