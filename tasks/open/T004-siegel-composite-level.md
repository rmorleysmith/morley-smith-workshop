# T004: Siegel modular forms with composite level: Fourier expansion and the cusps of `Γ₀⁽²⁾(32)`

Base branch: `main` after pull request 21 is merged, otherwise `deep/2026-12-14-part2`.
Folder for new files: `tau-track/TauTrack/SiegelLevel/` (new files only). Existing files that may change: none.
Size estimate: 1 500–4 000 lines. Written: 14 Dec 2026.

## Goal

`docs/STRUCTURES.md` 1.270 and 1.272 give Siegel modular forms with level (`SiegelLevelForm n k N χ`), the theta
series of an even lattice as an element, Siegel's `Φ` at every cusp for prime level, and the Yoshida lifts at 11
and 37b as non-zero cusp forms. The level-32 lift `yoshidaCusp32Form` (the Tunnell level) is a form, and `Φ`
vanishes on two of its double cosets only. This task completes composite level: the Fourier expansion of a general
`SiegelLevelForm`, the description of the cusps of `Γ₀⁽ⁿ⁾(N)` for composite `N`, and `yoshidaCusp32Form` as a cusp
form.

## Target statements

1. **Fourier expansion.** Every `F : SiegelLevelForm n k N χ` has `F(Z) = Σ_T a(T) e^{πi tr(TZ)}` over
   half-integral `T ≥ 0`, and every slash `F|γ` has an expansion in `e^{πi tr(TZ)/N}`; `IsCuspForm F` iff every
   slash has `a(T) = 0` unless `T > 0` (the analogue of `phi_eq_zero_iff_isCusp'`). The level-one version is
   `Siegel/FourierExpansion.lean` (`SiegelModularForm.hasSum_fourier`): restate its argument for a periodic,
   bounded, holomorphic function.
2. **Double cosets at composite level.** For `N = 2^a` (at least `N = 32`), or general `N`: a decomposition of
   `Sp(4, ℤ)` (or `Sp(2(n+1), ℤ)`) into finitely many sets `Γ₀(N)·g_i·P`, generalising `exists_decomposition`
   (`Klingen.lean`, proved for primes); the script `scripts/numerics/siegel_level_cusps.py` lists the orbit sizes
   at small `N` and can be extended.
3. **The boundary value at the other cusps.** For `g_i` with `gcd(c, N) ∉ {1, N}`, the boundary value of `Θ_L|γ` as
   a combination of components `θ_{L,a}` of the vector-valued theta series of degree one (`siegelThetaVec`).
4. **Cuspidality at 32.** `(yoshidaCusp32Form (Fin 1 ⊕ Fin 1)).IsCuspForm`. The combination
   `(Θ_{R₁} − 3Θ_{R₂} + 2Θ_{I₁₂})/6` vanishes in degree 1 as scalar theta series; the cusp condition needs the
   same combination of the relevant components to vanish. Check this numerically first; if it fails at some cusp,
   the correct statement is the list of boundary values, and that is the deliverable.
5. Stretch: `γ ↦ R(γ)` as a `MonoidHom` (existence, uniqueness and multiplicativity are in `Covariance.lean`,
   `Unique.lean`).

## What exists

`SiegelLevel/` (thirteen files; read `docs/SIEGEL-LEVEL.md` first, in particular §9–§12 on what is open):
`Covariance.lean` (Weil operators), `Gamma0.lean`, `Generation.lean`, `Character.lean`, `Form.lean`,
`Yoshida.lean`, `Unique.lean`, `Boundary.lean` (`BoundaryOp`, `KRel`), `Klingen.lean` (`exists_decomposition`,
primes), `Cusp.lean` (`BoundaryPair`, `IsCuspForm`, the results at 11, 37, 32), `Fourier.lean`.
Level one: `Siegel/Form.lean`, `Siegel/FourierExpansion.lean`. Level-32 orders: `GrossZagier/YoshidaGenusTwo.lean`
(grep `yoshidaCusp32`), STRUCTURES 1.248.

## Acceptance

- `lake build` of the new modules under the cap, exit 0.
- `#print axioms` standard for the Fourier expansion theorem, the decomposition, and the level-32 statement.
- The script extended to `N = 32` with the boundary values checked numerically at a representative of each cusp.
