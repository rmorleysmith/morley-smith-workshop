# S73 — Singularities and blow-up: Navier–Stokes as moments (probe, modelling only)

Roadmap row S73 (4 Dec 2026; unparks S37). A probe: the Clay problem is not attacked and no progress
on it is claimed. Pursue only if the criterion in §5 is met.

## 1. What exists (searched 4 Dec 2026)

- **Our corpus** (`grep -rli "navier\|shell model\|dyadic\|blow-up\|blowup"` over `tau-track/TauTrack`,
  `docs`, `scripts`): hits only in `docs/ROADMAP.md` (S37, S73 rows), `docs/S43-PROGRESS.md`,
  `docs/S45-PROGRESS.md`, `docs/SIEGEL-EIGEN-ROUTE.md` (algebraic-geometry blow-ups, unrelated). No Lean
  on fluids, shell models or ODE blow-up. Nearest machinery: S45 Epstein zeta of lattices, S57
  derivations (`D_log = −d/ds`).
- **Mathlib** (octo `search query`: "Navier-Stokes equations", "finite time blow-up of ODE solution",
  "dyadic shell model energy cascade" — top hits unrelated: `NormedSpace.isVonNBounded_iff`,
  `ODE_solution_unique_of_mem_Icc_left`, `Dyadic.shiftLeft`; `grep -rl Navier Mathlib/` empty). ODE
  existence/uniqueness (`Analysis/ODE/`, Picard–Lindelöf, Gronwall) exists; no blow-up theorem.
- **TauCeti** (pin in tau-track, `grep -rli navier`): `Analysis/ODE/Gronwall/Power.lean` (Bihari power
  inequalities `y' ≤ C y^p`, upper bounds and the lifespan *lower* bound, cited for Leray's enstrophy
  bound), `Examples/Analysis/ODE/PowerDifferentialInequality.lean`, Sobolev files
  (`Ladyzhenskaya`, `GagliardoNirenberg/L2`, `Homogeneous`, `BesselPotential/TameProduct`,
  `AubinLions/WholeSpace`, `Poincare/Wirtinger/Divergence`). No Navier–Stokes equation, no shell model.
  The blow-up direction (`y' ≥ c y^p` ⇒ lifespan upper bound) is ours below.
- **physlib `FluidDynamics/`**: no local checkout (`find ~ -maxdepth 6 -type d -name FluidDynamics`
  empty); not checked. To read online before stage (a).

## 2. Stages and first Lean targets

- **(a) Energy and Sobolev moments on `T³`.** Galerkin truncation on `{k ∈ ℤ³ : |k| ≤ K}`; first target:
  the bilinear term `⟨B(u,u), u⟩ = 0` for divergence-free finite Fourier sums, giving Leray's energy
  identity `E' = −2ν ∑ |k|²|û_k|²` for the truncation.
- **(b) Dyadic shell model.** Done in part (§4).
- **(c) Shell sums as Dirichlet/Mellin objects.** First target: for `e_n ≥ 0` supported on `n = λ^j`,
  the moment `M_s = ∑ λ^{2sj} e_j` as a Dirichlet series in `−2s` with abscissa `σ_c`; Lean: blow-up of
  `M_s` at time `t` ⇔ `σ_c(t) ≤ s` (moment blow-up is an abscissa crossing). Then log-periodic profiles
  ↔ poles on `s₀ + 2πiℤ/log λ`.
- **(d) Bridges.** Recorded as conjectures C1–C4 in `docs/PHYSICS-LINKS.md` §A29.

## 3. Classical sources

- J. Leray, *Sur le mouvement d'un liquide visqueux emplissant l'espace*, Acta Math. 63 (1934).
- J. T. Beale, T. Kato, A. Majda, *Remarks on the breakdown of smooth solutions for the 3-D Euler
  equations*, Comm. Math. Phys. 94 (1984).
- N. H. Katz, N. Pavlović, *Finite time blow-up for a dyadic model of the Euler equations*, Trans.
  AMS 357 (2005); A. Cheskidov, *Blow-up in finite time for the dyadic model of the Navier–Stokes
  equations*, Trans. AMS 360 (2008); earlier Desnyansky–Novikov (1974), Obukhov (1971).
- T. Tao, *Finite time blowup for an averaged three-dimensional Navier–Stokes equation*, J. AMS 29 (2016).
- D. Alpöge, T. Buckmaster, claim of 20 Nov 2026 (`github.com/tristanbuckmaster/navier-stokes`):
  blow-up for unforced NS via a backward discretely self-similar profile; conditional on an unreleased
  numerical certificate. **Unverified.**

## 4. Stage (b) result (Lean, `TauTrack/S73/DyadicShell.lean`, standard axioms)

Model `a_j' = λ^{j−1}a_{j−1}² − λ^j a_j a_{j+1}`, truncated at shell `N`.
- `sum_mul_field_eq_zero`: the flux `Φ_j = λ^j a_j² a_{j+1}` telescopes; the nonlinearity is energy-neutral.
- `energy_const`, `shell_sq_le_energy`: energy is constant along any solution; every shell is bounded by it.
- `lifespan_le_of_riccati`: `M' ≥ cM²`, `c, M(0) > 0` on `[0,T)` ⇒ `T ≤ 1/(cM(0))`.

**What blocked the full statement.** Finite truncations never blow up (bounded energy, finitely many
shells, so all moments are bounded). Blow-up needs the infinite system: existence of solutions in a
weighted `ℓ²`, differentiation of the infinite energy sum, and the Katz–Pavlović/Cheskidov estimate that
a moment obeys a superlinear inequality for positive data. That estimate is the analytic heart and is
not formalised. Next Lean target: the infinite model in `ℓ²` with positive data, energy *non-increasing*
(the anomalous dissipation of Cheskidov–Friedlander–Pavlović), then the moment inequality.

## 5. Promising?

S73 is worth pursuing if the Dirichlet/Mellin machinery gives something not already plain in physical
space, for instance: (i) a Lean theorem that a moment blow-up time equals an abscissa crossing of a
Dirichlet series built from the shells, with the energy as the value at `s = 0`; or (ii) the
`D_log`-derivation identity turning the flux telescoping into a Leibniz rule that *produces* the
Cheskidov inequality, rather than restating it; or (iii) the log-periodic poles of a discretely
self-similar profile computed for an explicit shell model and matched to its numerics. If after (c) the
Dirichlet language only renames sums, stop.

## 6. Round 2: particles on the orbifold, Noether charges (4 Dec 2026)

The owner asked to model the flow of particles on the orbifold itself, as the June corpus's
reservoir did, using the moments and Eisenstein series already in the workshop, and to bring in
Noether's theorem (angular momentum). Earlier work found: IDEAS-LOG 19 Nov 2026 (Noether: the
functional equation is a discrete symmetry with a conserved sign, the continuous symmetry is dilation,
Satake angles as rotations); S42 stage 3 (`θ_n` as the heat kernel of `ℂ/ℤ[i]` in angular-momentum
channel `n`, `gaussTheta_eq_zero`: only `4 ∣ n` survives); `Zeros/Eisenstein.lean` (`E₄_ρ`, `E₆_I`, the
zero sets are the orbits of `ρ`, `i`); `Zeros/EisensteinValues.lean` (`E*(i, s) = 4ζ(s)L(s, χ₄)`,
`E*(ρ, s) = 6(√3/2)^s ζ(s)L(s, χ₋₃)`); the June reservoir (Fugue `02-threads/architecture.md`:
gradient flow of `|F|²` on `ℍ`).

**Lean** (`tau-track/TauTrack/S73/NoetherOrbifold.lean`, standard axioms, outline in
`docs/PROOF-OUTLINES.md`). A free particle on `ℍ` with its three Noether charges
`N = ẋ/y²`, `A = (xẋ + yẏ)/y²`, `X = ((x² − y²)ẋ + 2xyẏ)/y²` (translation, dilation, parabolic):
- `chargeN_const`, `chargeA_const`, `chargeX_const`: conserved along every geodesic
  (`isGeodesic_vertical` is a witness that the hypothesis is satisfiable);
- `charge_form_eq_zero`: the particle lies on `N(x² + y²) − 2Ax + X = 0`; its path is the semicircle
  whose endpoints are the roots of the binary quadratic form `Q = Nτ² − 2Aτ + X`;
- `casimir_eq`: `A² − NX = (ẋ² + ẏ²)/y²`: the discriminant of the conserved form is the energy;
- `height_bound`: `N₀² y(t)² ≤ A₀² − N₀X₀` for all time: with bounded energy the height (the cusp
  moment) stays bounded unless `N = 0`, the run into the cusp;
- `charges_T`, `charges_S`, `casimir_T`, `casimir_S`: on the orbifold the charge is a binary quadratic
  form up to Gauss's `SL(2, ℤ)` action, and the energy (discriminant) is a true invariant;
- `angMomI_S`, `angMomRho_ST`: the angular momenta about the cone points, `J_i = N + X` and
  `J_ρ = N + A + X`, are fixed by the order-2 rotation at `i` and the order-3 rotation at `ρ`.

**What this gives the probe.** The sign of the Casimir sorts the charges into the three kinds of
element of `SL(2, ℝ)`: positive discriminant are moving particles (geodesics; closed ones on the
orbifold ↔ classes of integral indefinite forms, Gauss, Sarnak 1982); zero are runs into the cusp;
negative are rotations about a point (the CM points; integral ones counted with weight
`1/|stabiliser|` by Hurwitz's class number `H(n)`, the coefficients of Zagier's weight-3/2 Eisenstein
series, which S66's `H(n₀f²) = (2h/w)(μχ ⋆ σ₁)(f)` already computes). The discrete Noether rule at
the cone points is the same as the Eisenstein selection rule: a weight-`k` form at `i` is multiplied
by `i^k` under the rotation, so `E_k(i) = 0` unless `4 ∣ k` (`E₆_I`); at `ρ`, `E_k(ρ) = 0` unless
`6 ∣ k` (`E₄_ρ`).

**Honest limit, and where blow-up could live.** In two dimensions incompressible flow does not blow
up: vorticity is carried by the particles (Kelvin's theorem, which is Noether's theorem for the
relabelling symmetry of the particles; Arnold 1966, Salmon 1988), and smooth solutions are global
(Wolibner 1933, Yudovich 1963; Ladyzhenskaya for 2D Navier–Stokes). The orbifold `SL(2, ℤ)\ℍ` is two
dimensional, so it is a model for the conservation laws, not for blow-up. The natural
three-dimensional home is its unit tangent bundle `SL(2, ℤ)\SL(2, ℝ)` (Milnor: the complement of the trefoil
knot in `S³`), on which the geodesic flow of this file lives and where vortex stretching is possible.

**Next targets.**
1. Lean: the Hamiltonian (area-preserving) flow of a stream function `ψ` on `ℍ` for the hyperbolic area
   `dx dy/y²` is divergence-free, and `ψ = |F|²` for a modular `F` gives the June reservoir rotated by
   90°: particles circulate on the level sets of `|F|²` instead of sliding down to its zeros.
2. Lean: integral charges `(N, −2A, X) ∈ ℤ³` of discriminant `−n` modulo `SL(2, ℤ)`, weighted, equal
   `H(n)`; then the energy-level generating function is the weight-3/2 Eisenstein series of S66.
3. Moments: the Fourier coefficients of the non-holomorphic `E(z, s)` at the cusp are
   `|n|^{s−1/2}σ_{1−2s}(|n|)`, divisor moments; their Sobolev moments `∑ n^{2σ}|σ_a(n)|²n^{−w}` are
   Ramanujan's `ζ(w)ζ(w−a)ζ(w−b)ζ(w−a−b)/ζ(2w−a−b)` (1916), so moment finiteness is an abscissa
   (criterion (i) of §5).
4. The geodesic flow on `SL(2, ℤ)\SL(2, ℝ)` as the 3D frame for stage (a).
