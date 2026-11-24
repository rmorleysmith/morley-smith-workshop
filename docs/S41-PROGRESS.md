# S41 progress (Ralph loop; instructions in docs/RALPH-S41.md)

## Stages
| Stage | Status | Files | Commit |
|---|---|---|---|
| 1. Lines on X, NS as Galois rep | **done 24 Nov 2026** | scripts/numerics/fermat_quartic_ns.py | see git log |
| 2a. Epstein zeta of any lattice: continuation, FE, residue (Lean) | **done 24 Nov 2026** | tau-track/TauTrack/S41/EpsteinFE.lean | see git log |
| 2b. Instance ℤ[i] ↦ 4ζ(s)L(s, χ₋₄), residue π; scaled flux lattice | next | | |
| 3. Hecke characters of K | pending | | |
| 4. Pole counting; T⊗T Euler factors | pending | | |
| 5. Table 109 / 212 / 404 | pending | | |
| 6. Λ², Sp(4) → SO(3,3) | pending | | |
| 7. Rankin–Selberg statements | pending | | |

## Results so far
- Stage 2a: the Epstein zeta function of every full lattice continues to `ℂ` with one simple pole at
  `n/2`, residue `π^{n/2}/(Γ(n/2) covol L)`, and `Λ_L(n/2 − s) = covol(L)⁻¹ Λ_{L^∨}(s)`. Lean lives in
  tau-track (it needs TauCeti), not in Workshop/ (Mathlib only). Builds with no `sorry`; axioms are
  `propext, Classical.choice, Quot.sound`. In rank 2 the residue is `π/covol(L)`, the Gauss-circle
  constant: by a Tauberian theorem (not formalised) the number of fluxes with `‖G‖² ≤ X` is
  `πX/covol + o(X)`.
- Stage 1: the 48 lines span NS (Gram rank 20, intersections tested over 𝔽₁₇ and 𝔽₄₁, identical);
  Gal(ℚ(ζ₈)/ℚ) acts with character (20, 2, −4, 2) = 5·1 ⊕ 3χ₋₄ ⊕ 6χ₈ ⊕ 6χ₋₈, computed from the
  geometry, and equal to the character read off point counts for all 167 primes 3 ≤ p < 1000
  (#X(𝔽_p) − 1 − p² − a_p(η(4z)⁶) = p·t(p)). Runs in ~3 s.

## Reusable components
- `TauTrack.S41.epsteinFEPair L` (`tau-track/TauTrack/S41/EpsteinFE.lean`): the radial theta series of
  any full lattice `L` of a mixed space and of its dual as a Mathlib `WeakFEPair` (weight `n/2`, root
  number `covol(L)⁻¹`).
- `completedEpstein_eq`, `completedEpstein_sub`: `Λ_L = π^{−s}Γ(s)Z_L` for `Re s > n/2`;
  `Λ_L(n/2 − s) = covol(L)⁻¹ Λ_{L^∨}(s)`.
- `epsteinCont L`, `epsteinCont_eq`, `differentiableAt_epsteinCont`: the continuation of `Z_L`,
  holomorphic off `n/2`.
- `tendsto_epsteinCont_residue`: residue `π^{n/2}/(Γ(n/2) covol(L))` at `s = n/2`.
- `fermat_quartic_ns.py`: exact `rank_and_basis`, `solve` over ℚ; Galois trace on a lattice spanned by
  permuted curves (trace of the permutation in a basis of the span) — reusable for any surface whose NS
  is spanned by Galois-permuted curves.

## Open problems / hard lemmas
- (none yet)

## Library searches
- Stage 2 (24 Nov 2026). Already in our own tree: rank 2 is done (S22(b), S27(a)):
  `Zeros/TwoSquares.lean` (`∑′(c² + d²)^{−s} = 4ζ(s)L(s, χ₄)`, real `s > 1`), `Zeros/IdealCount.lean`
  (`E*(i, s) = 4ζ_{ℚ(i)}(s)`), `Zeros/EisensteinFE.lean`, `Zeros/EisensteinValues.lean` (`E*(i, s)`
  continued, `= 4ζ(s)L(s, χ₄)` for all `s ≠ 1`, residue `π`). TauCeti (pin 83769e44):
  `LFunctions/Theta/Epstein.lean` (`epsteinZeta`, `radialMellin_eq_epsteinZeta`),
  `Theta/Inversion.lean` (`latticeTheta_inv`, Poisson on the mixed space), `Theta/Decay.lean`,
  `CanonicalEmbedding/PoissonSummation.lean` (`mixedDual`, biduality, `covolume_mixedDual`),
  `Theta/MellinKernel.lean` (Hecke's kernel over a unit domain; not needed here). No continuation or
  residue of `epsteinZeta` in TauCeti or Mathlib; Mathlib's `WeakFEPair`
  (`NumberTheory/LSeries/AbstractFuncEq.lean`) does the splitting. CFSG, Stacks, Weil: no Epstein zeta
  (searched the cloned trees by name on 16 Nov 2026 for S22; not re-searched).
