# Proof outlines

One short outline per formal result, so the machinery can be followed without reading Lean.
Private. Newest track first.

## Siegel track (`tau-track/TauTrack/Siegel/`)

### S1. The symplectic group acts on the Siegel upper half-space (`Basic.lean`, 11 Nov 2026)

Statement. `ℍ_n` = symmetric complex `n × n` matrices `Z` with `Im Z` positive definite. For a
real symplectic `M = (A B; C D)`: `CZ + D` is invertible, `M·Z = (AZ + B)(CZ + D)⁻¹` is in `ℍ_n`,
`1·Z = Z`, `(MN)·Z = M·(N·Z)`.

1. **One identity.** Write `P = AZ + B`, `Q = CZ + D`. The symplectic relations `AᵀC = CᵀA`,
   `BᵀD = DᵀB`, `AᵀD − CᵀB = 1` give `QᴴP − PᴴQ = Z − Zᴴ` (`key_conjTranspose`), and for
   symmetric `Z` also `QᵀP = PᵀQ` (`key_transpose`). Both are expansions of the products.
2. **Invertibility.** If `Qv = 0` then `vᴴ(QᴴP − PᴴQ)v = 0`, so `vᴴ(Im Z)v = 0`, so `v = 0`.
3. **Symmetry of `M·Z`.** From `QᵀP = PᵀQ`, multiply by `Q⁻ᵀ` on the left and `Q⁻¹` on the right.
4. **Imaginary part.** `Im(M·Z) = Q⁻ᴴ (Im Z) Q⁻¹` (`imH_act`), from step 1. A positive definite
   matrix conjugated by an invertible one is positive definite.
5. **Real versus complex.** `Im Z` is a real matrix; steps 2 and 4 use it as a complex Hermitian
   matrix. `posDef_cx_iff` shows the two notions of positive definite agree (split a complex
   vector into real and imaginary parts; the cross terms cancel by symmetry).
6. **Action law.** For the product `MN`: `P_{MN}(Z) = P_M(N·Z)·Q_N(Z)` and
   `Q_{MN}(Z) = Q_M(N·Z)·Q_N(Z)` (`num_mul`, `den_mul`, block multiplication). Divide.

Sources. Mathlib: `Matrix.symplecticGroup`, `fromBlocks_mem_iff` (the three block relations),
`Matrix.PosDef`. Checked elsewhere: Cobord/ZetaThetaFunctions has the same action (Lean
v4.33.0-rc1, no licence file, so not used).

### S2. Siegel modular forms: the definition (`Form.lean`, 11 Nov 2026)

Definitions.
- `j(M, Z) = det(CZ + D)`.
- `(F ∣[k] M)(Z) = j(M, Z)^(−k) · F(M·Z)` for `M ∈ Sp(2n, ℝ)`.
- `F` is **holomorphic** when `X ↦ F((X + Xᵀ)/2)` is complex differentiable on the set of all
  square matrices `X` whose symmetric part lies in `ℍ_n`. That set is open, and `(X + Xᵀ)/2` is a
  linear retraction onto symmetric matrices, so this is holomorphy in the `n(n+1)/2` coordinates.
- `F` is **bounded at infinity** when it is bounded on some region `Im Z ≥ c·1`.
- `SiegelModularForm n k`: holomorphic, `F ∣[k] γ = F` for all `γ ∈ Sp(2n, ℤ)`, bounded at
  infinity.

Proved.
1. **Cocycle.** `j(MN, Z) = j(M, N·Z) · j(N, Z)`: determinant of `den_mul` from S1.
2. **Slash is a right action.** `F ∣ (MN) = (F ∣ M) ∣ N`, from the cocycle and the action law.
   Registered as Mathlib's `SlashAction`.
3. **Weights add.** `(FG) ∣[k+l] M = (F ∣[k] M)(G ∣[l] M)`. So forms of weight `k` are closed
   under sums and scalars, products land in weight `k + l`, constants have weight `0`.
4. **The domain is open** (`isOpen_domain`): preimage of the open cone of positive definite
   matrices (TauCeti `Matrix.isOpen_setOfPred_posDef_selfAdjoint`) under `X ↦ Im((X + Xᵀ)/2)`.
5. **Transformation law** `F(γ·Z) = det(CZ + D)^k F(Z)` (`map_smul`).

Not proved: boundedness on *every* region `Im Z ≥ c·1` (equivalent for invariant holomorphic
`F`; for `n ≥ 2` it is Koecher's principle); that `F ∣ M` is holomorphic for real `M`.

### S2, degree one: Siegel modular forms are modular forms (`DegreeOne.lean`, 11 Nov 2026)

Statement. Every `F : SiegelModularForm (Fin 1) k` gives a Mathlib `ModularForm 𝒮ℒ k` with the
same values, and conversely (`exists_modularForm`, `exists_siegelModularForm`).

1. **Points.** `z ↦ (z)` identifies `ℍ` with `ℍ_1` (a `1 × 1` real matrix is positive definite
   exactly when its entry is positive).
2. **Groups.** `(a b; c d) ↦` the block matrix with `1 × 1` blocks maps `SL(2, ℤ)` into
   `Sp(2, ℤ)`; it is onto because the third block relation is `ad − bc = 1`.
3. **Actions agree.** `(AZ + B)(CZ + D)⁻¹ = (az + b)/(cz + d)` and `det(CZ + D) = cz + d`.
4. **Invariance.** Translate `F(γ·Z) = j^k F(Z)` into Mathlib's `f ∣[k] γ = f`, and back.
5. **Holomorphy.** Mathlib: `f` is holomorphic iff `f ∘ ofComplex` is differentiable on
   `{Im z > 0}`. Compose with the linear maps `w ↦ (w)` and `X ↦ X₀₀`.
6. **Boundedness.** `Im Z ≥ c·1` reads `Im z ≥ c`; Mathlib's `IsBoundedAtImInfty` is "bounded on
   some `Im z ≥ A`". At level one every cusp is a translate of `∞` and `f` is invariant
   (Mathlib `OnePoint.isBoundedAt_iff_forall_SL2Z`).

Example (`Examples.lean`). The theta series of an even unimodular lattice of rank `2k` is a
Siegel modular form of degree one and weight `k`: TauCeti's `ZLattice.thetaForm` plus the
comparison.

### What exists elsewhere for the next stage (checked 11 Nov 2026)

- **TauCeti** (our pin): lattice theta series in degree one with the inversion law
  (`ThetaSeries/Inversion.lean`), by Poisson summation over a lattice
  (`Analysis/Fourier/PoissonSummation`) applied to the Gaussian `exp(πi(−1/τ)‖x‖²)`; the Fourier
  transform of that Gaussian has a *scalar* parameter only.
- **Cobord/ZetaThetaFunctions**: the Riemann theta function of degree `g` under the generators
  `T`, `GL`, `S` of `Sp(2g, ℤ)`, with a rank-`g` Poisson summation for a matrix Gaussian. Lean
  v4.33.0-rc1, no licence file: a guide to the route, not importable.
- **bjbraams/lean-DLMF**: Riemann theta convergence and a modular file (earlier scan: has
  `sorry`s).
- **Mathlib, CFSG, Stacks, Weil**: nothing on Siegel modular forms found (Mathlib and TauCeti by
  local text search at our pin; the AxiomMath repositories by GitHub code search).

## Level one and level eleven

See the description field of each `formalization.yaml`:
`Workshop/RamanujanCongruences`, `tau-track/TauTrack/LevelEleven`, `tau-track/TauTrack/RamanujanTau`,
`Workshop/HeckePropagation`.
