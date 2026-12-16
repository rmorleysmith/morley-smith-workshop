# The four curves at the corners of the modular triangle

Formalised 16 Dec 2026 on branch `deep/corners-fourcurves`. The Lean files are in
`tau-track/TauTrack/Corners/FourCurves/`. The exact checks are in
`scripts/numerics/corners/fourcurves/fourcurves.py`.

**Status.**
- No `sorry`, `axiom` or `native_decide`.
- Every theorem named below prints `[propext, Classical.choice, Quot.sound]` under `#print axioms`.
- Each module builds in a few seconds. Peak resident memory is about 5.0 GB, measured with `/usr/bin/time -v` on `lake build`.

## Setting

**Coordinates.** We use S42's Plücker coordinates `(x₁₂, x₁₃, x₁₄ | x₃₄, x₂₄, x₂₃)` on `H² = Λ²ℤ⁴`.
- On `E_τ` (the first factor), `e₁ ↔ −τ` and `e₃ ↔ 1`.
- On `E_τ′` (the second factor), `e₂ ↔ −τ′` and `e₄ ↔ 1`.
- The intersection form is S51's `inter = −wedgeZ`. It is the coefficient of `e₁∧e₃∧e₂∧e₄` in `x ∧ y`, taken in the complex orientation.

**The four curves.**
- `E × 0 = e₁₃` and `0 × E = e₂₄`.
- `Δ = e₁₃ + e₁₄ + e₂₄ + e₂₃`.
- `Γ_α` is the graph of `α ∈ Hom(E_τ, E_τ′)`. In S51's notation `α = (p, q, r, s)`, its class is `(−q, 1, p | r, ps − qr, s)`.

## Results by module

### `Lattice.lean`: H² is even, unimodular and of signature (3, 3)
- `H2_even_unimodular_signature`:
  - `x·x` is even;
  - every linear form is `inter x ·` for exactly one `x` (`inter_perfect`);
  - `det = −1` (`det_interGram`);
  - over `ℚ`, `sigPos = sigNeg = 3`. This uses Mathlib's Sylvester invariants and an explicit `U³` basis.
- Link to the Klein quadric:
  - `inter_kleinToLatticeEquiv`: `x·y = −pfPair`, so `x·x = −2 Pf(x)`.
  - `inter_pluckerZ`: for decomposable classes, `x·y` is the 4 × 4 determinant in the complex order.

### `PrincipalCM.lean`: the point `τ² + bτ + c = 0` with `D = b² − 4c < 0`
- **Néron–Severi and endomorphisms.**
  - `mem_hodgeClasses_principal`: `NS = {x₃₄ = c x₁₂, x₂₃ = x₁₄ + b x₁₂}`.
  - `mem_homLattice_principal`: `End(E_τ) = ℤ ⊕ ℤτ`.
- **The four curves.**
  - `span_fourCurves` and `integralHodgeConjectureFor_principal`: they span NS over `ℤ`.
  - `gram_fourCurves_principal`: their Gram matrix is `[[0,1,1,c],[1,0,1,1],[1,1,0,1+b+c],[c,1,1+b+c,0]]`.
  - `det_gram_fourCurves_principal`: its determinant is `D`.
- **The transcendental lattice `T = NS^⊥`.**
  - `mem_trPrin_iff`: it has basis `e₁₄ − e₂₃ − b e₃₄`, `e₁₂ − c e₃₄`.
  - `gram_trBasis`: its Gram matrix is `[[2, b], [b, 2c]]`.
  - `inter_self_eq_two_normSq`: `y² = 2|y₁₄ − y₁₂τ|²`.
  - `wedge_omegaProd_eq_period`: this is the period map.
- **Gluing (Nikulin 1979).**
  - `ker_gluePrin` and `ker_glueNSPrin`: `NS ⊕ T` is the kernel of both glue maps.
  - `discEquivPrin`: `NS^∨/NS ≅ Λ²ℤ⁴/(NS ⊕ T) ≅ T^∨/T`.
  - `index_glue_principal`: the index is `|D|`.

### `Corners.lean`: the two corners
- **At `i`, where `(b, c) = (0, 1)`.**
  - The general objects reduce to S42's `hodgeI`, S43's `classGraphI` and `algEiEi`, and S48's `nsLattice 1` and `trLattice 1`. S43's integral Hodge theorem is recovered as `integralHodgeConjectureFor_EiEi'`.
  - Gram determinant `−4`.
  - `T = ⟨2⟩²`, and `trGaussianEquiv` and `inter_trGaussianEquiv` give `T ≅ (ℤ[i], 2N)`, using Mathlib's `GaussianInt`.
  - Discriminant groups: `discT_i_equiv` and `discNS_i_equiv` give `ℤ/2 × ℤ/2`.
- **At `ρ`, where `(b, c) = (1, 1)`.**
  - `nsPrin_rho` and `classGraphTau_rho` match Zeta12's `NSRho` and `classGraphRho`.
  - `integralHodgeConjectureFor_ERhoERho`: `E × 0`, `0 × E`, `Δ` and `Γ_ρ` span `NS(E_ρ × E_ρ)` over `ℤ`. This is the `E_ρ` analogue of S43.
  - Gram `[[0,1,1,1],[1,0,1,1],[1,1,0,3],[1,1,3,0]]`, determinant `−3`.
  - `T = A₂`. `trIsometry` gives `T ≅ (ℤ + ℤρ, 2|·|²)`.
  - Discriminant group `ℤ/3`, glue index 3.
- `fourCurves_at_corners` collects both corners in one statement.

### `Stabilisers.lean`: the fourth curve is the graph of an automorphism
- `smul_eq_self_iff_mem`: `γ • z = z` exactly when the automorphy factor `u = cz + d` lies in `End(E_z)`. In S51's coordinates, `u = homOfMatrix γ = (d, c, b, a)`, and `deg u = det γ` (`degree_homOfMatrix`).
- `stabilizerEquivAut`: `Stab_{SL₂(ℤ)}(z) ≅ Aut(E_z)`.
- Combined with TauCeti's stabiliser orders:
  - `card_aut_I`: `E_i` has 4 automorphisms;
  - `card_aut_rho`: `E_ρ` has 6;
  - `card_aut_of_orbit_ne`: every other `E_z` has only `±1`.
- `inter_classDiag_graphAut`: `Δ·Γ_γ = 2 − tr γ`. With TauCeti's trace bound, `inter_classDiag_graphAut_mem` gives `Δ·Γ_γ ∈ {1, 2, 3}` for `γ ≠ ±1`. Also `Γ_γ² = 0`.
- `corners_stabilisers`:
  - `S` has order 4 and `Γ_S = Γ_i`, with `Δ·Γ = 2`;
  - `ST` has order 6 and `u = ρ + 1`, with `Δ·Γ = 1`;
  - `(ST)²` has order 3 and `Γ_{(ST)²} = Γ_ρ`, with `Δ·Γ = 3`.

### `Contrast.lean`: away from the corners
- `fourCurvesBasis` and `finrank_nsPrin`: at every principal CM point the four curves are a `ℤ`-basis of NS, so the Picard number is 4.
- `four_mul_degree`: `4 deg(m + nτ) = (2m − bn)² + |D| n²`.
- `aut_iff`: if `|D| > 4`, then `Aut(E_τ) = {±1}`.
- `span_graph_eq_iff`: `E × 0`, `0 × E`, `Δ`, `Γ_α` span NS exactly when the `τ`-coefficient of `α` is `±1`.
- `exists_aut_graph_basis_iff`: the fourth curve can be the graph of an automorphism exactly when `D ∈ {−3, −4}`.
- `orbit_corner_iff`: this happens exactly when `τ` is on the orbit of `i` or of `ρ`.
- `contrast`: if `|D| > 4`, every admissible `Γ_α` has `deg α ≥ |D|/4 > 1`.
- Worked example at `D = −7` (`τ² + τ + 2 = 0`):
  - Gram `[[0,1,1,2],[1,0,1,1],[1,1,0,4],[2,1,4,0]]` with determinant `−7`;
  - `deg τ = 2` and `Δ·Γ_τ = 4`;
  - the point lies on neither corner orbit.

### `ShiodaMitani.lean` and `SelfProduct.lean`
- **The pair `E_τ × E_{aτ+b}`.** `shiodaMitani` covers every `a > 0` with `b² < 4ac`, and needs no primitivity.
  - The point `τ` exists in `ℍ`.
  - The Hodge classes of `E_τ × E_{aτ+b}` are `x₁₄ = a x₂₃`, `x₃₄ = c x₁₂ − b x₂₃`.
  - `T = NS^⊥` has basis `u1 = e₂₃ − a e₁₄`, `u2 = −e₁₂ − b e₁₄ + c e₃₄`.
  - Its Gram matrix is `2Q = [[2a, b], [b, 2c]]`, and the glue index is `|D|`.
  - This is the lattice computation in Shioda–Mitani (1974).
- **The self-product `E_τ × E_τ`.** Take `f = (a, B, aC)` with `gcd(a, B) = 1`.
  - `selfProduct`: `T(E_τ × E_τ)` has Gram `2(a², B, C)`.
  - `(a², B, C)` is the Dirichlet composition `f ∘ f` (Cox, Lemma 3.2). TauCeti's `picClass_mul_picClass_of_united` identifies its class with `[f]²`.
- **`D = −20`.**
  - `gram_trSelf20` and `gram_trSelf_twenty'`: `T(E_τ × E_τ) = ⟨2⟩ ⊕ ⟨10⟩`.
  - `not_isometric_twenty`: this lattice is not isometric to `2Q` for `Q = [2, 2, 3]`.
- `classNumberOne`: for `D = −3, −4, −7, −8, −11, −19, −43, −67, −163`, the glue index of `E_τ × E_τ` is `|D|`.

## Corrections to the brief's wording

1. **The orders at `ρ`.** `ρ` has order 3, not 6. The order-6 generator of `Aut(E_ρ)` is `ρ + 1 = −ρ²`. Its graph has `Δ·Γ = 1`, while the graph of `ρ` has `Δ·Γ = 3`. Either graph completes `E × 0`, `0 × E`, `Δ` to a basis of the same lattice, of determinant `−3`.
2. **Self-products carry `Q²`, not `Q`.**
   - For `τ` a root of a primitive `Q`, `T(E_τ × E_τ)` is `2Q²` in the class group.
   - The lattice `2Q` belongs to `E_τ × E_{aτ+b}`.
   - As lattices, `2Q²` is isometric to `2Q` exactly when `Q²` is `Q` or `Q⁻¹`, that is, when `[Q]³ = 1`.
     - This holds for every class-number-one discriminant.
     - It also holds for classes of order 3, such as `[2, 1, 3]` at `D = −23`.
   - The smallest counterexample is `D = −15`, `Q = [2, 1, 2]`. The counterexample formalised is `D = −20`. Both are checked by the script.
3. **Picard number.** "NS has rank 4" holds at every CM point. What distinguishes the corners is not the rank but the degree of the fourth generator.

## Exact checks

`fourcurves.py` recomputes everything from `dz₁ ∧ dz₂` and wedge products, in exact arithmetic over `ℚ(τ)`. It does not use the Lean formulas.

| Check | Range |
|---|---|
| Principal points | 678 pairs `(b, c)` with `c ≤ 40` |
| Shioda–Mitani | 2828 forms with `a, c ≤ 12` |
| `T(E_τ × E_τ) ~ 2Q²`, and `≅ 2Q` exactly when `[Q]³ = 1` | 1108 primitive reduced forms, `|D| ≤ 400` |
| United shape | 995 forms |
| Stabilisers and contrast | as stated in `Stabilisers.lean` and `Contrast.lean` |

## Open, with the searches behind each item

1. **The general `Q²` law** for every primitive `Q`. It would need a united representative `(a, B, aC)` in each class. TauCeti's `exists_smul_eq_united` gives a united pair, not a single self-united form.
   - octo "composition of binary quadratic forms class group" found only Mathlib's `ClassGroup` API.
   - Grepping TauCeti found `BinaryQuadraticForm/Ideal/Composition.lean`.
2. **The discriminant quadratic form.** Here `q_NS = −q_T` is proved only at the level of groups.
   - octo "discriminant form of a lattice quadratic form on dual quotient" found only `QuadraticForm.discr`.
   - Grepping TauCeti and TauTrack for `discriminantForm` found only number-field discriminants.
   - S75's `GlueBraiding` treats the case `E_i × E_{Ni}`.
3. **The signature of NS is (1, 3)** (Hodge index theorem). It follows from `T` being definite of rank 2 inside a (3, 3) lattice, but it is not stated.
   - octo "signature of Neron-Severi lattice Hodge index theorem" found only `QuadraticForm.sigPos_add_finrank_le_of_nonpos`.
4. **The classification half of Shioda–Mitani.** Every singular abelian surface is some `E_τ × E_τ′`, and `T` determines the surface. Neither is formalised. Neither is the Shioda–Inose K3 with the same `T` (Shioda–Inose 1977).
