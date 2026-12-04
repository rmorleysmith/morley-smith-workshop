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
