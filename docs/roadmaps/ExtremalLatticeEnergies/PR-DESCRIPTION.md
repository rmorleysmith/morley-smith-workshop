# Add roadmap: `ExtremalLatticeEnergies`

## Summary

This PR adds a new roadmap `TauCetiRoadmap/ExtremalLatticeEnergies/` (arXiv topic `math.NT`) specifying the analytic and variational theory of extremal lattice energies, from Montgomery's hexagonal minimum (1988) and the Rankin–Cassels–Ennola–Diananda Epstein zeta theorem (1953–1964) through universal optimality of `A₂` among planar lattices (Cohn–Kumar 2007) and higher-dimensional local universal optimality of `A₂`, `D₄`, `E₈`, and `Λ₂₄` (Coulangeon 2006; Sarnak–Strömbergsson 2006; Coulangeon–Schürmann 2012).

### Files added

- `TauCetiRoadmap/ExtremalLatticeEnergies/metadata.toml` — arXiv topic (`math.NT`).
- `TauCetiRoadmap/ExtremalLatticeEnergies/README.md` — full specification across six sequential layers (`Layer 0`–`Layer 5`), conventions, worked examples, downstream consumers, scope boundaries, exact supplier contracts, and references.
- `TauCetiRoadmap/ExtremalLatticeEnergies/Suggested.lean` — suggested Lean 4 headline definitions and `sorry`-admitted theorem signatures prototyping Layers 0–5 directly against Mathlib and verified Tau Ceti APIs (`PosDefForm`, `UpperHalfPlane.epsteinZeta`, `UpperHalfPlane.logPeriod`, `TauCeti.meromorphicContinuation`, `TauCeti.hausdorff_bernstein_widder_onIoi`, and Tau Ceti's `A₂`, `D₄`, `E₈`, and Leech lattices).

Generated roadmap lists (`README.md`, issue templates, `TauCetiRoadmap.lean`) are left untouched per `CONTRIBUTING.md`.

## Layer overview

- **Layer 0 (§§0.1–0.4):** Normalized lattice theta functions `Θ_A(t)` on `PosDefForm n`, planar bijection `ℍ ≃ₜ unitDetForms 2`, general-rank Poisson inversion `Θ_A(t) = (det A)^(-1/2) t^(-n/2) Θ_{A⁻¹}(1/t)`, Epstein zeta Mellin transform and meromorphic continuation with residue at `s = n/2` and `E_A(0) = -1`, and the Kronecker–Mellin exact integral identity linking `Θ_τ`, `(Im τ)⁶ |Δ(τ)|`, and the flat-torus Laplacian determinant `det'(Δ_{T_τ}) = (Im τ) |η(τ)|⁴`.
- **Layer 1 (§§1.1–1.3):** `SL₂(ℤ)` half-fundamental-domain reduction, cusp coercivity and attainment, orbifold stationarity and Hessian symmetry at `i` and `ρ`, nondegenerate saddle-point theorem for `ℤ²`, and 1D shifted Jacobi theta product derivative bounds.
- **Layer 2 (§§2.1–2.3):** Montgomery's strict horizontal monotonicity (`∂_x Θ_{x+iy}(t) < 0` for `y ≥ 1/2`, `0 < x < 1/2`), unit-arc and vertical-boundary monotonicity (`∂_y Θ_{±1/2 + iy}(t) > 0` for `y > √3/2`), and global unique hexagonal minimum of `Θ_τ(t)`.
- **Layer 3 (§§3.1–3.2):** Rankin–Cassels–Ennola–Diananda unique hexagonal minimum of `E_τ(s)` for all `s > 1` and all continued `s > 0` (`s ≠ 1`), and Osgood–Phillips–Sarnak unique hexagonal maximum of `(Im τ)⁶ |Δ(τ)|` and `det'(Δ_{T_τ})`.
- **Layer 4 (§§4.1–4.2):** Lattice energies of completely monotonic potentials via Tau Ceti's open-half-line Hausdorff–Bernstein–Widder theorem and Tonelli's theorem, deducing universal optimality (and strict `SL₂(ℤ)`-uniqueness) of `A₂` among covolume-one planar lattices.
- **Layer 5 (§§5.1–5.4):** Exponential curves `u ↦ A exp(u A⁻¹ H)` on `SL_n(ℝ)/SO(n)`, first and second variations of `Θ_A(t)` and `E_A(s)`, all-shells spherical `2`- and `4`-design theorems (distinguishing minimal-shell strong perfection from all-shells `4`-designs), exact Epstein Hessian for all `s > n/2`, theta Hessian duality, and local universal optimality of `A₂`, `D₄`, `E₈`, and `Λ₂₄` (including the two-shell estimate needed at `t = 1` for `Λ₂₄`).

## Scope & supplier boundaries

- Directly builds on already-landed Tau Ceti APIs (`PosDefForm.Basic`, `PosDefForm.Gram`, `DedekindEta.LimitFormula`, `ThetaSeries.Basic`, `CompletelyMonotone.Bernstein.OpenHalfLine`, `Meromorphic.Continuation`, and the root/Leech lattices) together with verified sections of `LatticePackingsAndPerfectForms` (`§§0.1–0.3, 0.5, 1.1–1.2, 4.4, 5.1–5.3, 5.7`), `ThetaSeries` (`§§1.1, 1.6, 2.1, 2.3, 3.1, 8.4`), and `SpecialFunctionsTheta` (`§§4.1, 5.1`).
- Explicitly excludes non-lattice global universal optimality in dimensions `8` and `24` via radial Fourier interpolation (Cohn–Kumar–Miller–Radchenko–Viazovska 2022), which belongs to a separate future roadmap.
- Cites `morley-smith-formal` (`HexagonalMinimum`, `EpsteinZeta`) strictly as secondary formalization provenance per `#porting-existing-work`.

## AI attribution

I selected the mathematical scope, layer architecture, and design boundaries, and reviewed the resulting roadmap and signatures; Gemini assisted with surveying the pinned Mathlib and Tau Ceti libraries, drafting the prose in `README.md` and signatures in `Suggested.lean`, and checking supplier section numbers, normalizations, and variational signs. Claude reviewed the draft: it recomputed the numerical Checks, checked the citations to Montgomery (1988) against the paper, and rewrote the route of §2.2.
