# T001: Poincaré series on Γ₀(N) and holomorphic projection

Base branch: `main` after the deep-run pull request (21) is merged, otherwise `deep/2026-12-14-part2`.
Folder for new files: `tau-track/TauTrack/HolProj/`. Existing files that may change: none.
Size estimate: 3 000–6 000 lines. Written: 14 Dec 2026.

## Goal

Holomorphic projection for cusp forms of integral weight on `Γ₀(N)`: for a smooth function `F` on `ℍ` with the
weight-`k` transformation law under `Γ₀(N)` and moderate growth at every cusp, the cusp form `π_hol F` with
`⟨f, F⟩ = ⟨f, π_hol F⟩` for every cusp form `f`, and its Fourier coefficients

  `c_m(π_hol F) = ((4πm)^{k−1}/(k−2)!) ∫₀^∞ a_m(y) e^{−2πmy} y^{k−2} dy`,  where `F(z) = Σ_m a_m(y) e(mx)`.

This is the missing analytic input of the Gross–Zagier derivative formula (`docs/DEEP-RUN-PLAN-PART-2.md` §9.4):
the corpus has the non-holomorphic Eisenstein series and the Rankin–Selberg integral for every level
(`S69/TwistFE.lean`, `GrossZagier/RankinSelbergOne.lean`), but nothing that turns a non-holomorphic product into a
cusp form with computable coefficients.

## Target statements

1. Poincaré series `P_{m,k,N}(z) = Σ_{γ ∈ Γ_∞∖Γ₀(N)} e(mγz) j(γ, z)^{−k}` for `k ≥ 4`, `m ≥ 1`: absolute and
   locally uniform convergence, a cusp form of weight `k` on `Γ₀(N)` (as Mathlib's `CuspForm ((Gamma0 N).map (mapGL ℝ)) k`),
   and the reproducing property `⟨f, P_m⟩ = ((k−2)!/(4πm)^{k−1}) · a_m(f)` for every cusp form `f`, with the
   Petersson product the corpus already uses (`peterssonInnerFd`, or Tau Ceti's coset version; choose one and
   prove the bridge if both are needed).
2. Spanning: the `P_m` span the cusp forms (from the reproducing property and non-degeneracy).
3. Holomorphic projection for `k ≥ 4`: existence of `π_hol F` with the pairing property and the coefficient
   formula, under an explicit growth hypothesis on `F` at every cusp (for instance `F(γz)j(γ, z)^{−k} = O(y^{−ε})`
   uniformly), by unfolding against `P_m`.
4. Stretch: weight 2 (Sturm's theorem with Hecke's convergence trick: `P_m(z, s)` with `|j|^{−2s}` and the limit
   `s → 0`), which is the case Gross–Zagier uses. If the limit is out of reach, the pairing form
   `⟨f, F⟩ = Σ ...` against a Hecke eigenbasis is an acceptable replacement; say which was done.

## Stages

1. Convergence and invariance of `P_m` for `k ≥ 4` on `Γ₀(N)`; cuspidality at every cusp.
2. Unfolding: `⟨f, P_m⟩ = ∫₀^∞∫₀¹ f(z) e(−m z̄) y^{k−2} dx dy` and the reproducing formula.
3. Holomorphic projection for `k ≥ 4` with the coefficient formula.
4. Stretch: weight 2.

## What exists

- Level one: `ShimuraKohnen/PoincareUnfold.lean`, `ShimuraKohnen/LiftAdjoint.lean`, `ShimuraKohnen/AdjointValue.lean`,
  `ShimuraKohnen/KohnenZagierWeightK.lean` (Poincaré series and unfolding in the Jacobi and plus-space settings;
  closure induction on generators for invariance of integrals). Read how unfolding over `Γ_∞∖SL₂(ℤ)` is done
  there before writing the level-`N` version.
- Petersson products: `peterssonInnerFd` (grep `def peterssonInnerFd`), Tau Ceti's `peterssonInnerCosetsₛₗ`,
  `peterssonOrthogonal`.
- Level `N`, cosets and fundamental domains: `GrossZagier/RankinSelbergOne.lean` (`domainN`, integrals over a
  fundamental domain of `Γ₀(N)`), `S69/TwistFE.lean`.
- Absent (grep of 14 Dec 2026 over `TauTrack` and Tau Ceti): holomorphic projection for modular forms (Tau Ceti's
  `holomorphicProjection` is the `(1,0)`-projection of an almost complex structure, a different object);
  Poincaré series on `Γ₀(N)` for general `N`.

## Route

Suggested: cosets `Γ_∞∖Γ₀(N)` as coprime pairs `(c, d)` with `N | c`, up to sign, and a majorant by the
non-holomorphic Eisenstein series of `S69/TwistFE.lean`; unfolding as in `PoincareUnfold.lean`; holomorphic
projection by defining `π_hol F` through its coefficients, checking the pairing against each `P_m`, and
concluding by spanning (no Gram matrix of the `P_m` is needed).

## Acceptance

- `lake build TauTrack.HolProj.<Top>` under the cap, exit 0.
- `#print axioms` = `[propext, Classical.choice, Quot.sound]` for the Poincaré series as a cusp form, the
  reproducing property, spanning, and the holomorphic projection theorem.
- A script `scripts/numerics/holproj_check.py` comparing, for `N = 11, k = 4` and `N = 1, k = 12`, the
  reproducing constant against a numerical Petersson product.
