# T021: the mirror at the ramified prime, mirror parity = root number, and Ramanujan isogeny graphs

Base branch: `main` after pull request 21 is merged, otherwise `deep/2026-12-14-part2`. Folder for new files:
`tau-track/TauTrack/Corners/Mirror/`. Existing files that may change: none.
Size estimate: 1 500–4 000 lines. Written: 16 Dec 2026.

## Goal

At prime level `p`, the classes of maximal orders of the quaternion algebra ramified at `p` and `∞` carry two kinds of
structure: an involution from the prime `p`, and a regular graph from each prime `ℓ ≠ p`. This task proves both as
theorems, first at the 13 levels whose data are in `tau-track/TauTrack/TernarySplit/`, then in general where the
inputs exist.

The facts are all checked exactly in `scripts/numerics/corners/equilibrium/voronoi_configurations.py` (parts 5–8),
and stated in `docs/CORNERS-KEY-FACTS.md` K12–K14 and STRUCTURES 1.328–1.329.

## Data already in the corpus

- `TernarySplit/Q{p}*.lean`:
  - the weights `w{p} : Fin h → ℕ`;
  - the quaternary forms `q{p}_i_j` of the lattices `I_i^{−1}I_j`, normalised so that `q = 2·nrd/N(I_i^{−1}I_j)`;
  - the theta and Brandt data.
- `MassFormula/ClassList.lean`: `structure ClassList`, with `card_units` and `row_sum`.
- `PrimeLevel/` (`BrandtModularity`, `BrandtPlaneEigen`, `HeckeEigenCut`) and `GrossPrime/` (Brandt eigenvectors of
  the curves).

## Target statements

Write `B(m)_ij = r_ij(m)/(2w_j)`, where `r_ij(m) = #{x : q_ij(x) = 2m}`.

1. **The mirror, per level.** For each of the 13 levels:
   - an explicit involution `σ : Fin h → Fin h` such that `q_ii` and `q_σ(i)σ(i)` are isometric, with an explicit
     integer matrix as witness, and such that the fixed points of `σ` are exactly the classes with an isometry not
     in `O_i^× × O_i^×` acting by left and right multiplication;
   - `B(p) = P_σ`, the permutation matrix of `σ`;
   - `B(ℓ)` commutes with `P_σ` for `ℓ ≤ 13`.
2. **Mirror parity = root number, per curve.** For each of the 14 curves in the `CURVES` table of the script (given
   by Weierstrass coefficients), with `ψ_E` its Brandt eigenvector: `ψ_E ∘ σ = a_p(E)·ψ_E`. Here `a_p(E) = ±1` is the
   root number. It is `+1` at `p = 11, 17, 19, 67, 73, 109, 113` and for `[1, 1, 0, 4, 5]` at 89. It is `−1` at
   `p = 43, 53, 61, 163, 197` and for `[1, 1, 1, −1, 0]` at 89. As a corollary, `ψ_E` vanishes on every fixed point
   of `σ` when `a_p(E) = −1`.
3. **Ramanujan, per level.** For each level and each prime `ℓ ≤ 13`, `ℓ ≠ p`:
   - `B(ℓ)` has non-negative integer entries and row sums `ℓ + 1`;
   - `w_j B(ℓ)_ij = w_i B(ℓ)_ji`;
   - every eigenvalue `λ ≠ ℓ + 1` satisfies `λ² ≤ 4ℓ`.

   For the eigenvalue bound, factor the characteristic polynomial over `ℤ` (the factors are the Hecke fields of the
   newforms), and certify each factor by an explicit Sturm sequence or by a sign-change certificate at rational
   points inside `[−2√ℓ, 2√ℓ]`.
4. **Doubled symmetry and the genus of `X₀(p)⁺`, per level.**
   - `#{fixed points of σ} = ν/2`, where `ν = h(−4p) + [p ≡ 3 (4)]·h(−p)`, using TauCeti or TauTrack class numbers.
   - `(h − #fixed points)/2` equals the genus of `X₀(p)/w_p`. Where the genus of `X₀(p)` is in Lean, through the lane
     `deep/corners-integers` theorem `genus_X0_prime`, use it.
5. **Stretch: the general statements.**
   - For a `ClassList` at prime level `p`: `B(p)` is an involution commuting with every `B(m)`, `p ∤ m`, from the
     unique two-sided ideal of norm `p`.
   - The Eichler–Shimura comparison that identifies its eigenvalue on `ψ_E` with `a_p(E)`.

   Record precisely which classical inputs the general proofs need and whether Mathlib, TauCeti or TauTrack has them.

## Classical sources (recalled)

- Gross, *Heights and the special values of L-series*, CMS Conf. Proc. 7 (1987), §2. The Hecke operator `t_p` on the
  Brandt module is the involution induced by Frobenius on supersingular points.
- Pizer, *Ramanujan graphs and Hecke operators*, Bull. AMS 23 (1990).
- Eichler, *Quaternäre quadratische Formen und die Riemannsche Vermutung für die Kongruenzzetafunktion* (1954).
- At prime level `p`, for the newform `f` of `E`: `a_p = −w_p` and root number `ε = −w_p`, where `w_p` is the Fricke
  eigenvalue.

## Rules

- No `sorry`, `axiom` or `native_decide`. `decide +kernel` only for light finite checks; split large ones.
- Headline theorems must print only `[propext, Classical.choice, Quot.sound]` under `#print axioms`.
- Named hypotheses must be true and must not contain the conclusion.
- New files only, in the folder above. Build one module at a time under a memory cap.
- Report: headline theorems with names and files, `#print axioms` output, peak memory, and what is open with the
  searches behind it.
