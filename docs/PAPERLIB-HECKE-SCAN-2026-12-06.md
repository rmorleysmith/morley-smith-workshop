# PaperLib Hecke L-function scan

**Date:** 6 Dec 2026.
**PaperLib commit read:** `91adefe6461210c45db016e24d90cbff62062886` (google-deepmind/formal-papers `main`, committed 2026-12-05T22:52Z). The Hecke files below all last changed in the Copybara import `73c76b4ba5` (2026-12-04).
**Method:** files fetched read-only with `gh api …/contents/<path>?ref=<sha>` into a scratch `src/` folder (Appendix C). The PaperLib import closure was walked transitively by `tools/closure.py` (regex on `[public] [meta] import [all] X`). Every closure module was grepped for `megatheorem|axiom|sorry|admit`, and also for `native_decide|implemented_by|@[extern|unsafe|opaque|ofReduceBool|skipKernel|run_cmd|run_elab|#exit|addDecl|elab|macro|Lean.Elab|trustCompiler`. TauCeti definitions were read with `git show d91980bd:<path>` in our local TauCeti clone. Nothing was built.

## 0. Verdict

| need | PaperLib | status |
|---|---|---|
| (a) entire completion ξ_χ = (\|d_K\| N𝔣)^{s/2} · Γ-factors · L(s,χ) | `rayClassLFunctionData χ` (RayClassAnalytic.lean L68–78). Dirichlet agreement is L158 and its identity is RayClassUnfolding.lean L972. Entire for χ ≠ 1: `polarOrder = 0` plus `HasMeromorphicContinuation` (L174–307) | **proved**, no megatheorem |
| (b) FE with explicit Γ_ℝ(s + a_v), Γ_ℂ(s) and root number W(χ), \|W\| = 1 | `rayClassLFunctionData_hasFunctionalEquation` (L311–338). W is `rayClassRootNumber` (RootNumber.lean L392), an explicit normalised Gauss sum; `norm_rayClassRootNumber` is L436 | **proved**. The FE is stated through TauCeti's `dual` card, Λ_χ(s) = W(χ)·conj Λ_χ(1 − s̄). The χ⁻¹ form is a short corollary that is not stated (§3) |
| (c) order ≤ 1 | `rayClassLFunctionData_isFiniteOrder` (L353, proof gives `OrderLE · 1`). Also `orderLE_rayClassFEPair_Λ₀ : OrderLE Λ₀ 1` (RayClassMellin.lean L785); strip and band bounds (StripBounds.lean L1181) | **proved** |
| (d) explicit / Riesz-type formula | `hecke_smooth_explicit_formula` (ExplicitFormula.lean L1143), in **contour form**: prime sum = pole − Σ_ρ zeros − m(0)F(0) + (2π)⁻¹∫ on Re s = −½ of −L′/L. Also the Hadamard partial-fraction formula for the entire completion (Hadamard.lean L1361) | **proved**, unconditional once `heckeTate_strong` is supplied (HeckeMaster.lean L49, L537). It is not Weil's form: the archimedean side is left as a line integral of −L′/L |

**Megatheorems:** none. No module in the closure imports `PaperLib.Meta` or `PaperLib.Meta.Megatheorem`. The `megatheorem` command (Megatheorem.lean) needs that import to emit its `private axiom …megatheoremAx`, and the closure has no `axiom`, `sorry` or `admit` tokens. The only two text hits are the word "megatheorem" in docstring prose (HeckeContinuation.lean L36, L519). The 141 TauCeti modules the closure imports directly were also grepped at the pin d91980bd, with no hits. HeckeMaster.lean L404–406 claims "complete proof under standard Lean axioms", and the code bears that out: every hypothesis-taking theorem (`hecke_smooth_explicit_formula`, `hecke_strip_and_band_bounds`, `deuring_heilbronn_repulsion`, …) is fed the proved `heckeTate_strong`.

**Caveat:** no public Lean build of this commit can be seen. `Lean Action CI` runs only on PRs and on a non-public `merge` branch, and its recent runs show `action_required`. The only checks on `main` are the static-site build/deploy, which succeeded. The lakefile sets `warningAsError = true`, `warn.sorry = true` and an axiom-allowlist audit exe (`propext`, `Classical.choice`, `Quot.sound` plus registered megatheorems).

## 1. Statements (compact quotations)

Paths are relative to `PaperLib/NumberTheory/ClassFieldHecke/`, and all declarations are in namespace `TauCeti.LFunctions` unless noted otherwise.

### 1.1 Master statement

`HeckeZeroExplicit.lean` L391, `public theorem heckeTate_analyticZeros_explicitFormula_and_primeIdeal.{u, v}` has seven conjuncts:
1. `∀ (K : Type u) [NumberField K] (χ : PrimitiveRayClassCharacter K), ∃ d : AnalyticLFunctionData, d.degree = finrank ℚ K ∧ (d.conductor : ℕ) = |discr K| * absNorm χ.conductor.finitePart ∧ d.coeff = normCoeff K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction ∧ (∀ s, 0 < s.re → d.gammaFactor s ≠ 0) ∧ (χ.character ≠ 1 → d.polarOrder = 0) ∧ (χ.character = 1 → d.polarOrder = single 0 1 + single 1 1) ∧ d.HasDirichletAgreement ∧ d.HasMeromorphicContinuation ∧ d.HasFunctionalEquation ∧ d.IsFiniteOrder ∧ (χ.character ≠ 1 → Differentiable ℂ (lFunction d)) ∧ (χ.character = 1 → ∀ s ≠ 1, AnalyticAt ℂ (lFunction d) s)`.
2. The prime ideal theorem for unitary Größencharacters, `primeIdealHeckeSum ψ S =o[atTop] x / log x`.
3. A Weiss-type zero-free region with at most one exceptional real zero, band counts `≤ C_LO(log(|d_K| N𝔣) + n log(|t|+3))`, nonvanishing on `−½ ≤ Re s ≤ 0, s ≠ 0`, `ord_{s=0} ≤ n`, and a bound for `‖−L′/L(−½ + it)‖`.
4. Log-free zero density with Deuring–Heilbronn repulsion.
5. **The smooth explicit formula** (as in §1.5, with `rayClassHeckeL χ := heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character`, L211).
6. Stark's bound for real zeros of ζ_L.
7. Heilbronn–Stark quadratic-subfield descent.

The proof (L460) is `heckeTate_master_proof` (HeckeAnalytic/HeckeMaster.lean L406–548), whose first conjunct is `heckeTate_rayClass_continuation χ` (RayClassAnalytic.lean L535).

Corollaries: `heckeContinuation_and_zeroExplicit_corollaries` (HeckeZeroExplicit.lean L1247) gives the following.
- `dedekindZetaC K` is analytic on `ℂ∖{1}` and equals `dedekindZeta K` on `Re s > 1`.
- `χ ≠ 1 → Differentiable ℂ (heckeLFunctionC χ)` for imprimitive χ as well.
- `heckeLFunctionC χ s = LSeries (normCoeff …) s` on `Re s > 1`.
- `ζ_L = ∏_χ L(s, χ)` for abelian `L/K` (Takagi–Artin), and the same over intermediate fields.
- Prime-ideal equidistribution, plus refined zero-free, Stark and descent statements.

### 1.2 (a) The record and its completion

`HeckeAnalytic/RayClassAnalytic.lean`:
```lean
def rayClassLFunctionData (χ : PrimitiveRayClassCharacter K) : AnalyticLFunctionData where   -- L68
  coeff := TauCeti.normCoeff K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction
  conductor := ⟨|discr K| * Ideal.absNorm χ.conductor.finitePart, _⟩
  gammaR := Multiset.replicate (nrRealPlaces K - χ.conductor.infinitePart.card) 0 +
    Multiset.replicate χ.conductor.infinitePart.card 1
  gammaC := Multiset.replicate (nrComplexPlaces K) 0
  rootNumber := rayClassRootNumber χ
  completed := (rayClassFEPair χ).Λ
  polarOrder := if χ = 1 then Finsupp.single 0 1 + Finsupp.single 1 1 else 0
theorem rayClassLFunctionData_gammaFactor (χ) (s) : (rayClassLFunctionData χ).gammaFactor s =      -- L138
    Gammaℝ s ^ (nrRealPlaces K - χ.conductor.infinitePart.card) *
      Gammaℝ (s + 1) ^ χ.conductor.infinitePart.card * Gammaℂ s ^ nrComplexPlaces K
theorem rayClassLFunctionData_hasDirichletAgreement (χ) : (rayClassLFunctionData χ).HasDirichletAgreement   -- L158
theorem rayClassLFunctionData_hasMeromorphicContinuation (χ) : …HasMeromorphicContinuation                 -- L174
theorem differentiable_rayClassLFunctionData_lFunction (hχ : χ.character ≠ 1) :
    Differentiable ℂ (lFunction (rayClassLFunctionData χ))                                              -- L471
theorem rayClassLFunctionData_lFunction_eq_heckeLFunctionC (χ) :
    lFunction (rayClassLFunctionData χ) = heckeLFunctionC χ.character                                   -- L519
```
`HeckeAnalytic/RayClassUnfolding.lean` L972:
```lean
theorem rayClassFEPair_Λ_eq_dirichlet (χ) (hs : 1 < s.re) : (rayClassFEPair χ).Λ s =
  ((|discr K| * absNorm χ.conductor.finitePart : ℕ) : ℂ) ^ (s / 2) *
    (Gammaℝ s ^ (nrRealPlaces K - #𝔣∞) * Gammaℝ (s + 1) ^ #𝔣∞ * Gammaℂ s ^ nrComplexPlaces K) *
    LSeries (normCoeff K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction) s
```
TauCeti's predicates (`TauCeti/NumberTheory/LFunctions/Data/Basic.lean` at d91980bd):
- `HasDirichletAgreement`, L174: `coeff 1 = 1`, `0 < degree`, and `completed s = N^(s/2) * gammaFactor s * LSeries coeff s` for `1 < s.re`.
- `HasMeromorphicContinuation`, L183: `completed` is meromorphic, the pole order is exact on the support of `polarOrder`, and `completed` is `AnalyticAt` every `p` with `polarOrder p = 0`.

For χ ≠ 1, `polarOrder = 0`, so the completion is analytic at every point, i.e. **entire**. The proof also shows `completed = Λ₀` (RayClassAnalytic.lean L300–307), because the kernel constant is `rayClassKernelConst_of_ne_one = 0` (RayClassMellin.lean L295).

### 1.3 (b) Functional equation and root number

TauCeti `Data/Basic.lean` L193–197:
```lean
structure HasFunctionalEquation : Prop where
  norm_rootNumber : ‖d.rootNumber‖ = 1
  polarOrder_one_sub_conj : ∀ s, d.polarOrder (1 - conj s) = d.polarOrder s
  completed_eq : ∀ s, d.polarOrder s = 0 → d.polarOrder (1 - conj s) = 0 →
    d.completed s = d.rootNumber * d.dual.completed (1 - s)      -- dual.completed z = conj (completed (conj z))
```
`dual` (L122) has conjugated coefficients, so for unitary χ the dual card carries χ̄ = χ⁻¹.

PaperLib, `RayClassAnalytic.lean` L309–338:
```lean
/-- … `Λ(s, χ) = W(χ) * Λ(1 - s, χ⁻¹)` with `‖W(χ)‖ = 1`. -/
theorem rayClassLFunctionData_hasFunctionalEquation (χ) : (rayClassLFunctionData χ).HasFunctionalEquation
```
The proof is Mathlib's `WeakFEPair.functional_equation` plus `rayClassFEPair_symm_Λ` (RayClassMellin.lean L725): `(rayClassFEPair χ).symm.Λ s = conj ((rayClassFEPair χ).Λ (conj s))`.

The FE pair, `RayClassMellin.lean` L679–707:
```lean
def rayClassFEPair (χ) : WeakFEPair ℂ where
  f u := 2 * rayClassKernel χ (u ^ 2);  g u := 2 * rayClassKernel χ⁻¹ (u ^ 2)
  k := 1;  ε := rayClassRootNumber χ
  f₀ := 2 * rayClassKernelConst χ;  g₀ := 2 * rayClassKernelConst χ⁻¹
  h_feq … := by … rayClassKernel_inv χ …      -- theta inversion, private theorem L490:
-- rayClassKernel χ (1/u) = rayClassRootNumber χ * √u * rayClassKernel χ⁻¹ u
```
The root number, `RootNumber.lean` L392:
```lean
def rayClassRootNumber (χ) : ℂ :=   -- y₀ ∈ (𝔣𝔇)⁻¹ with (y₀)𝔣𝔇 = 𝔟₀ coprime to 𝔣
  (-I) ^ #𝔣∞ * (rayClassGaussSum χ y₀ _ / √(N 𝔣)) * χ(𝔟₀) * ∏_{w ∈ 𝔣∞} sign(w(y₀))
```
Results on it:
- `rayClassRootNumber_eq` (L404) shows independence of the choice of `(y₀, 𝔟₀)`.
- `norm_rayClassRootNumber : ‖W(χ)‖ = 1` (L436), via `norm_rayClassGaussSum = √N𝔣` (GaussSum.lean L1124).
- `conj_rayClassRootNumber : conj W(χ) = W(χ⁻¹)` (L457).
- `rayClassRootNumber_mul_inv : W(χ) W(χ⁻¹) = 1` (L482).
- `rayClassRootNumber_one : W(1) = 1` (L495).

### 1.4 (c) Growth

- **Order ≤ 1.** `rayClassLFunctionData_isFiniteOrder` (RayClassAnalytic.lean L353; the proof is `refine ⟨1, _⟩`). `orderLE_rayClassFEPair_Λ₀ : OrderLE (rayClassFEPair χ).Λ₀ 1` (RayClassMellin.lean L785).
- **TauCeti's predicate is the standard one.** `OrderLE f A := ∀ A' > A, f =O[cobounded ℂ] fun s ↦ exp (‖s‖ ^ A')` (TauCeti/Analysis/Complex/GrowthOrder.lean L53 at d91980bd). `AnalyticLFunctionData.IsFiniteOrder := TauCeti.IsFiniteOrder d.entireCompletion` (Zeros/Completion/FiniteOrder.lean L27).
- **Generic upgrade.** `orderLE_entireCompletion_one` (GammaBounds.lean L1068) turns any finite-order record with these gamma shapes into order ≤ 1.
- **Vertical bounds.** `hecke_strip_and_band_bounds` (StripBounds.lean L1181) gives the band zero counts, `‖−L′/L(−½+it)‖ ≤ C_LO(log(|d_K|N𝔣) + n log(|t|+3))`, nonvanishing on `−½ ≤ Re s ≤ 0, s ≠ 0`, and `ord_0 ≤ n`. `hecke_strip_convexity_of_tate` (ConvexityBound.lean L1186) gives convexity on `Re s ≥ ½`.

### 1.5 (d) Explicit formula and Hadamard

`HeckeAnalytic/ExplicitFormula.lean` L1143:
```lean
theorem hecke_smooth_explicit_formula (hHT : <conjunct 1 of §1.1, with gammaR ⊆ {0,1}, gammaC = 0>)
    (χ : RayClassCharacter 𝔪) {f : ℝ → ℝ} (hf : IsAdmissibleContourWeight f) {x : ℝ} (hx : 1 < x) :
  Summable (strip-zero terms) ∧ Integrable (left-line integrand) ∧
  (log x)⁻¹ * ∑ᶠ n, normCoeff K (χ_prim … .vonMangoldtTransform) n * f (log n / log x)
    = 1_{χ=1} · F(−log x) − ∑' ρ ∈ criticalStrip, ord_ρ L · F(−ρ log x) − ord_0 L · F(0)
      + (2π)⁻¹ ∫ t, (−L′/L)(−½ + it) · F(−(−½ + it) log x)
```
Here `F = bilatLaplace f`, `bilatLaplace f s = ∫ f(u) e^{−su} du` (HeckeContinuation.lean L979). The weight class is `IsAdmissibleContourWeight f := Continuous f ∧ supp f ⊆ [0,1] ∧ ∃ C > 0, ∀ s, |Re s| ≤ 2 → ‖F s‖ ≤ C/(1+‖s‖)²` (L991). `hHT` is discharged by `heckeTate_strong` (HeckeMaster.lean L49–85, L537).

Hadamard and log-derivative tools for the same records:
- `exists_hadamard_factorization_orderOne` (Hadamard.lean L855): `f z = z^m e^{A+Bz} ∏ E₁(z/ρ)` for entire f of order ≤ 1.
- `re_logDeriv_entireCompletion_eq_tsum` (Hadamard.lean L1361): `Re ξ′/ξ(s) = Σ_ρ m(ρ) Re (s−ρ)⁻¹`. It needs FE, order ≤ 1, ξ(0) ≠ 0 and zeros in `0 ≤ Re ≤ 1`.
- `logDeriv_entireCompletion_eq_add_logDeriv_lFunction` (GammaBounds.lean L535): `ξ′/ξ = Σ poles + ½ log N + γ′/γ + L′/L`.

There is no Weil-form statement with archimedean kernel and dual prime sum for Hecke L in PaperLib. The `StarkLagarias/ZetaExplicitFormula.lean` file (ClassFieldHecke) concerns ζ_K, and its Weil-form counterpart for ζ, ζ_K was our S75 target.

### 1.6 Other files asked about

- **`GrossencharacterGamma/Mellin/Unfolding/Theta`** are in the closure via `UnitaryHeckePNT`/`HeckeCharacterL`. They cover general unitary Größencharacters:
  - `heckeGammaFactor p m v s = ∏_w Γ_ℝ(mult w · (s − i v_w) + deg_w)` (GrossencharacterGamma.lean L331);
  - a weighted `WeakFEPair` with `k = ½`, `ε = 1` (`weightedMellinFEPair`, GrossencharacterMellin.lean L1048);
  - unfolding (GrossencharacterUnfolding.lean L794).

  They prove only continuation to `Re s > 0` and nonvanishing on `Re s ≥ 1` for unitary Hecke L (`exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter`, HeckeCharacterL.lean L932). There is **no global FE for infinite-order Größencharacters** there.
- **`IdelicZeta/*`** is Tate's thesis (local FEs at real, complex and nonarchimedean places, and `globalIdelicZeta_functional_eq : Z(f, c) = Z(f̂, ĉ)`, Sec3_2_2/IdelicMellin.lean L244). It links to Hecke L by:
  - `globalIdelicZeta_eq_modifiedIdelicZeta_mul_heckeFiniteL` (Sec3_4_1.lean L338, `Re s > 1`);
  - `finiteHeckeL_ofRayClassCharacter_eq_heckeLFunctionC` (Sec3_4_1/FiniteHeckeL.lean L970).

  `IdelicZeta/Sec3_2_1/HeckeRootNumber.lean` extends Gauss sums and `heckeRootNumber` to general `HeckeCharacter` (L1109, `norm_heckeRootNumber` L1162). It is an alternative route; the RayClassAnalytic route is the direct one for (a)–(c).
- **IdelicZeta closure:** 132 PaperLib modules, 127,285 lines (77 IdelicZeta + 55 others). Again there are no `PaperLib.Meta` imports and no `axiom`/`sorry`/`admit`. The two hits are the same HeckeContinuation docstrings.

## 2. Proof status and import closure

Seeds: `ClassFieldHecke.HeckeZeroExplicit` and `IdelicZeta.Sec3_2_1.HeckeRootNumber`. The closure is **53 PaperLib modules and 53,446 lines**, with 141 TauCeti, 72 Mathlib and 0 cslib imports.
- Sub-closure for (a)–(c), seeded at `RayClassAnalytic`: **10 modules, 9,734 lines, 45 TauCeti imports**. The essential chain is `ShiftedTheta, GaussSum → RootNumber → RayClassTheta → RayClassMellin → RayClassUnfolding → RayClassAnalytic (+ LSeries.Uncompleted)`, 7,766 lines. `ArtinCharacter`/`ArtinLFunction` are imported only for `toUnitaryIdealWeight_one_modulus_one`, which the ζ_K corollaries use.
- Sub-closure for (d), seeded at `ExplicitFormula`: **11 modules, 12,086 lines, 61 TauCeti imports**. It does not import RayClassAnalytic, because it takes `hHT` as a hypothesis.
- Union for (a)–(d): **18 modules, 19,094 lines**.


## 3. Shape of (b)

- **Pairing.** The FE pairs χ with **χ̄ = χ⁻¹** through TauCeti's `dual` card: `Λ_χ(s) = W(χ) · conj Λ_χ(1 − s̄)` for all s when χ ≠ 1. The dual card's coefficients are `conj a_n(χ) = a_n(χ⁻¹)`. The docstring states `Λ(s,χ) = W(χ) Λ(1−s, χ⁻¹)`. The literal form `(rayClassLFunctionData χ).completed s = W(χ) · (rayClassLFunctionData χ⁻¹).completed (1 − s)` is **not stated** as a theorem. It is a short corollary of `rayClassFEPair_symm_Λ` (RayClassMellin.lean L725), `conj_rayClassKernel`/`conj_rayClassKernelConst` (L443, L479, both `private`, so it needs re-proving or un-privating), and `inv_rayClassRootNumber` (RootNumber.lean L489). An alternative is the identity theorem applied to the two Dirichlet agreements. Estimated 10–40 lines.
- **Root number.** W(χ) is explicit: `(−i)^{#𝔣∞} τ(χ, y₀)/√N𝔣 · χ(𝔟₀) · ∏_{w∈𝔣∞} sgn w(y₀)`. This is the Neukirch VII normalisation, with `|W| = 1`, `conj W(χ) = W(χ̄)`, `W(χ)W(χ̄) = 1` and `W(1) = 1`.
- **Gamma factors.** They are explicit, with Mathlib's normalisation `Γ_ℝ(s) = π^{−s/2}Γ(s/2)`, `Γ_ℂ(s) = 2(2π)^{−s}Γ(s)`: `Γ_ℝ(s)^{r₁−#𝔣∞} Γ_ℝ(s+1)^{#𝔣∞} Γ_ℂ(s)^{r₂}`. Here a_v = 1 exactly at the real places in `χ.conductor.infinitePart`, which for a primitive χ are its ramified real places. Since `PrimitiveRayClassCharacter.isPrimitive` holds, the conductor's infinite part is minimal. The data are stored as counts (`Multiset.replicate`), not as a per-place function `v ↦ a_v`. The per-place product `∏_{v real} Γ_ℝ(s + a_v)` with `a_v = if v ∈ 𝔣∞ then 1 else 0` is a one-line `Finset.prod` split.
- **Conductor.** `N = |d_K| · N𝔣`, used as `N^{s/2}`.
- **Entire for χ ≠ 1.** Yes. `polarOrder = 0` together with `HasMeromorphicContinuation.analyticAt` gives analyticity at every point. For χ = 1 there are simple poles at 0 and 1, with exact orders proved (L217–284).

## 4. Portability onto our pin

| | PaperLib (`lean-toolchain`, `lake-manifest.json`) | ours (tau-track) |
|---|---|---|
| Lean | `leanprover/lean4:v4.36.0` | `leanprover/lean4:v4.37.0-rc1` |
| TauCeti | `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` (inputRev `v4.36.0`, 19 Nov 2026) | `0ebf08ec8a2f…` (`main-2026-12-01`) |
| Mathlib | `fc4f59e577fe…` (inputRev `v4.36.0`) | `31ce06eaadf4…` |
| cslib / cslib-frontier | `22b39634…` / `3edaa3eb…` | not needed: no closure module imports cslib |

- **Ancestry.** `d91980bd` is an ancestor of our `0ebf08ec`, with 14,273 TauCeti commits between them (`git rev-list --count`).
- **TauCeti module paths.** Of the 141 TauCeti modules the 53-module closure imports, **135 exist at the same path** in our checkout. Six were split into directories:
  - `Hecke.Primitive` → `Hecke/Primitive/{Basic,Rat}`;
  - `Hecke.EulerCorrection` → `Hecke/EulerCorrection/{Basic,Rat}`;
  - `LSeries.RiemannZeta` → `LSeries/RiemannZeta/*`;
  - `LSeries.Landau` → `LSeries/Landau/{Basic,Laplace}`;
  - `LSeries.SmoothedSum` → `LSeries/SmoothedSum/*`;
  - `Analysis.SpecialFunctions.Gamma.Vertical` → `Gamma/Vertical/*`.
- **Content drift.** 104 of the 135 common files changed since the pin (+6,879/−2,100 lines; `git diff --numstat`). For the (a)–(c) closure, 43 of 45 are at the same path (`Hecke.Primitive` and `Hecke.EulerCorrection` were split) and 35 changed (+2,500/−586). For (d), 59 of 61 are at the same path and 46 changed (+2,894/−851).
- **Declarations removed or renamed in TauCeti and used by the closure.** This is a token scan against the 4,210 short names deleted and not re-added between the pins, so it undercounts signature changes.
  - (a)–(c): `idealSetEquivPrincipal`, `idealSetEquivPrincipal_apply_fst`, `absNorm_idealSetEquivPrincipal_fst` (RayClassUnfolding) and `ofReal_mul_cpow` (ShiftedTheta).
  - (d): `abs_log_norm_Gamma_sub_stirling_le` (GammaBounds), `norm_weierstrassFactor_one_le_exp_sq` (Hadamard), `normCoeff_eq_sum_normFiber` (StripBounds).
- **Name clashes.** TauCeti has since added names that PaperLib declares in the same namespaces, which suggests TauCeti is absorbing parts of this work. Examples:
  - `TauCeti.LFunctions.dedekindZetaC_eq_dedekindZeta` (ours: LFunctions/DedekindZeta/Completed.lean L530);
  - `PrimitiveRayClassCharacter.character_eq_one_iff` (Hecke/Primitive/Basic.lean L193);
  - `traceAddChar` (NumberField/AddChar.lean L121);
  - `restrictNormalHom_rayClassArtinMap`;
  - `dedekindZetaC_rat_eq_riemannZeta`;
  - `one_le_rootDiscr`.

  In total, 12 public names in the (a)–(c) closure and 6 in the (d) closure need renaming or dropping.
- **Absence check on our pin (6 Dec 2026).** I listed `ls -R TauCeti/NumberTheory/LFunctions/Hecke` (Basic, ChangeModulus, Conjugate, Dirichlet, EulerCorrection/{Basic,Rat}, FamilyMellin, FamilyRieszRemainder, LogDeriv, ModFour, ModulusOne, Nonvanishing, Orthogonality, Primitive/{Basic,Rat}, Riesz, RieszMellin, RieszRemainder{,/Family,/Rat}). I also grepped all of `TauCeti/` for `rayClassFEPair|heckeFEPair|rayClassRootNumber|hecke.*functional equation|HeckeTate`, with no hits. `WeakFEPair` occurs only in Theta/Mellin, DedekindZeta/CompletedPartialZeta, Dirichlet GaussianTheta, LSeries/HurwitzZeta and generic LSeries files.

  Our TauCeti therefore has the completed **Dedekind** zeta with its FE (LFunctions/DedekindZeta/Completed.lean) and Dirichlet over ℚ, but **no Hecke L FE for χ ≠ 1 over a general K**. PaperLib's (a)–(c) would be new on our pin.
- **Porting estimate.**
  - (a)–(c): copy the 8-module chain (≈7.8k lines) into a tau-track folder under our own namespace, which avoids the clashes, and fix the imports for the two split modules. Then repair (i) the 4 renamed TauCeti lemmas, (ii) Mathlib drift from v4.36.0 to 31ce06ea, and (iii) Lean 4.36 → 4.37-rc1 elaboration changes.
  - This is comparable to our S73/S75 PaperLib ports but about ten times larger. I expect **1–3 working days of build-and-fix** for (a)–(c), plus about 1 day for (d)'s further 8 modules (≈9.9k lines; HeckeContinuation alone is 1,131 lines, mostly unrelated content that could be trimmed).
  - Rough rate: most files should need only local edits. The Stirling/digamma files feeding GammaBounds changed most (Stirling/Basic −229, SectorialDigamma −214), so they are the likeliest pain points for (d).
  - Bumping to a later TauCeti tag will not remove the work. The latest tag in our clone, `main-2026-12-05` (`edc8e93c3c`), still has no Hecke FE in `LFunctions/Hecke` (checked with `git grep` for `rayClassFEPair|rayClassRootNumber|heckeFEPair|HeckeTate|rootNumber` over `LFunctions/Hecke`, `LFunctions/Data` and `Global/RayClass`; the only hits are the generic `rootNumber` field in `Data/*`).

## 5. Is the statement true as stated? (vacuity audit)

- **The completion is a construction, not a definition made to satisfy the FE.**
  - `completed := (rayClassFEPair χ).Λ` is the Mellin transform of a theta kernel summed over the class group (`rayClassKernel`, RayClassMellin.lean L267).
  - `HasDirichletAgreement` pins it to `N^{s/2}γ(s)L(s,χ)` on `Re s > 1` (RayClassUnfolding.lean L972), so by the identity theorem it is the true Λ.
  - The FE comes from Mathlib's `WeakFEPair.functional_equation`, applied to the theta inversion `rayClassKernel_inv` (L490). That inversion is proved by Poisson summation (`shiftedLatticeTheta_inv`, ShiftedTheta.lean L677) and the dual Gauss-sum identity.
  - ε is the explicit Gauss-sum W(χ), with `|W| = 1` proved from `|τ| = √N𝔣`.
- **L is canonical.**
  - `heckeLFunctionC χ := meromorphicContinuation 1 (LSeries (normCoeff K χ.toUnitaryIdealWeight…))` (TauCeti Hecke/Basic.lean L75 at pin). It takes the value 0 if no continuation exists, but PaperLib proves that one does.
  - `toUnitaryIdealWeight` is χ on ideals prime to 𝔪 and 0 at bad primes. At the conductor of a primitive χ this is the primitive L-series.
- **Hypotheses are satisfiable.**
  - The only hypothesis is primitivity, and every `RayClassCharacter 𝔪` has `PrimitiveRayClassCharacter.of χ`.
  - `IsAdmissibleContourWeight` is satisfiable. I found no witness lemma in PaperLib, but by hand the tent `f(u) = max(0, 1 − |2u−1|)` is continuous, supported in [0,1], and has `F(s) = 4(1 − e^{−s/2})²/s²` up to sign, so `|F| ≤ C/(1+|s|)²` on `|Re s| ≤ 2`.
  - `hHT` and the other hypothesis-shaped inputs are discharged by proofs, not assumed.
- **The polar data are not doing hidden work.** `polarOrder` is a record field set to 0 for χ ≠ 1. Its correctness is forced by `HasMeromorphicContinuation` (analytic wherever `polarOrder = 0`), so entireness is genuinely proved, not declared.
- **Mild points.**
  - The FE is stated with `conj Λ_χ(1 − s̄)` rather than `Λ_{χ̄}(1 − s)`; see §3.
  - The gamma data are counts, not per-place.
  - `IsFiniteOrder` in the bundled statement is existential, but the proof provides order ≤ 1.
  - The explicit formula keeps the archimedean contribution inside a `Re s = −½` line integral of −L′/L, and pulls the zero at s = 0 out separately.
  - Nothing found is wrong or vacuous.

## Appendix A. Closure table (53 modules)

| # | module (PaperLib.NumberTheory.…) | lines | in (a)–(c) closure | in (d) closure | megatheorem / axiom / sorry / admit |
|---|---|---:|:-:|:-:|---|
| 1 | ClassFieldHecke.ArtinCharacter | 977 | yes | yes | none |
| 2 | ClassFieldHecke.ArtinLFunction | 991 | yes | yes | none |
| 3 | ClassFieldHecke.DedekindZeta | 999 |  |  | none |
| 4 | ClassFieldHecke.HeckeAnalytic.BrauerArtin | 1349 |  |  | none |
| 5 | ClassFieldHecke.HeckeAnalytic.ContourShift | 704 |  |  | none |
| 6 | ClassFieldHecke.HeckeAnalytic.ConvexityBound | 1276 |  |  | none |
| 7 | ClassFieldHecke.HeckeAnalytic.DeuringBounds | 959 |  |  | none |
| 8 | ClassFieldHecke.HeckeAnalytic.DeuringHeilbronn | 919 |  |  | none |
| 9 | ClassFieldHecke.HeckeAnalytic.DeuringSieve | 1402 |  |  | none |
| 10 | ClassFieldHecke.HeckeAnalytic.DiscriminantTower | 306 |  |  | none |
| 11 | ClassFieldHecke.HeckeAnalytic.ExplicitFormula | 1497 |  | yes | none |
| 12 | ClassFieldHecke.HeckeAnalytic.GammaBounds | 1157 |  | yes | none |
| 13 | ClassFieldHecke.HeckeAnalytic.GaussSum | 1198 | yes |  | none |
| 14 | ClassFieldHecke.HeckeAnalytic.GrossencharacterGamma | 708 |  |  | none |
| 15 | ClassFieldHecke.HeckeAnalytic.GrossencharacterMellin | 1153 |  |  | none |
| 16 | ClassFieldHecke.HeckeAnalytic.GrossencharacterTheta | 1162 |  |  | none |
| 17 | ClassFieldHecke.HeckeAnalytic.GrossencharacterUnfolding | 817 |  |  | none |
| 18 | ClassFieldHecke.HeckeAnalytic.Hadamard | 1393 |  | yes | none |
| 19 | ClassFieldHecke.HeckeAnalytic.HadamardDeriv | 1408 |  |  | none |
| 20 | ClassFieldHecke.HeckeAnalytic.HeckeCharacterL | 1373 |  |  | none |
| 21 | ClassFieldHecke.HeckeAnalytic.HeckeLatticeWeight | 940 |  |  | none |
| 22 | ClassFieldHecke.HeckeAnalytic.HeckeMaster | 550 |  |  | none |
| 23 | ClassFieldHecke.HeckeAnalytic.HeckeZetaAux | 79 |  |  | none |
| 24 | ClassFieldHecke.HeckeAnalytic.HeilbronnStark | 813 |  |  | none |
| 25 | ClassFieldHecke.HeckeAnalytic.LaplaceWeight | 1200 |  | yes | none |
| 26 | ClassFieldHecke.HeckeAnalytic.MellinShift | 1407 |  |  | none |
| 27 | ClassFieldHecke.HeckeAnalytic.PrimePolyDetector | 1341 |  |  | none |
| 28 | ClassFieldHecke.HeckeAnalytic.QuadraticIdealSum | 926 |  |  | none |
| 29 | ClassFieldHecke.HeckeAnalytic.RayClassAnalytic | 642 | yes |  | none |
| 30 | ClassFieldHecke.HeckeAnalytic.RayClassMellin | 795 | yes |  | none |
| 31 | ClassFieldHecke.HeckeAnalytic.RayClassTheta | 1194 | yes |  | none |
| 32 | ClassFieldHecke.HeckeAnalytic.RayClassUnfolding | 1097 | yes |  | none |
| 33 | ClassFieldHecke.HeckeAnalytic.RootNumber | 711 | yes |  | none |
| 34 | ClassFieldHecke.HeckeAnalytic.SelbergKernel | 812 |  |  | none |
| 35 | ClassFieldHecke.HeckeAnalytic.SelbergLargeSieve | 1084 |  |  | none |
| 36 | ClassFieldHecke.HeckeAnalytic.SelbergRatio | 728 |  |  | none |
| 37 | ClassFieldHecke.HeckeAnalytic.ShiftedTheta | 1371 | yes |  | none |
| 38 | ClassFieldHecke.HeckeAnalytic.StarkBound | 629 |  |  | none |
| 39 | ClassFieldHecke.HeckeAnalytic.StarkQuadratic | 763 |  |  | none |
| 40 | ClassFieldHecke.HeckeAnalytic.StripBounds | 1408 |  | yes | none |
| 41 | ClassFieldHecke.HeckeAnalytic.TuranPowerSum | 1400 |  |  | none |
| 42 | ClassFieldHecke.HeckeAnalytic.UnitaryHeckePNT | 763 |  |  | none |
| 43 | ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight | 723 |  |  | none |
| 44 | ClassFieldHecke.HeckeAnalytic.WeissZfr | 843 |  |  | none |
| 45 | ClassFieldHecke.HeckeAnalytic.ZeroDensityCore | 1323 |  |  | none |
| 46 | ClassFieldHecke.HeckeAnalytic.ZeroDetector | 1160 |  |  | none |
| 47 | ClassFieldHecke.HeckeAnalytic.ZeroDetectorCauchy | 641 |  |  | none |
| 48 | ClassFieldHecke.HeckeContinuation | 1131 |  | yes | L36: “The paired global Hecke–Tate continuation and Größencharacter prime id” (docstring prose); L519: “requirements of the Hecke–Tate continuation megatheorem for the trivia” (docstring prose) |
| 49 | ClassFieldHecke.HeckeZeroExplicit | 1403 |  |  | none |
| 50 | ClassFieldHecke.RayClassDensity | 958 |  | yes | none |
| 51 | IdelicZeta.Sec3_2_1.HeckeRootNumber | 1489 |  |  | none |
| 52 | LSeries.Uncompleted | 758 | yes | yes | none |
| 53 | NumberField.RootDiscriminant | 616 |  | yes | none |
| | **total** | **53446** | | | |


The two text hits are prose inside docstrings. The 53 seed-closure modules contain no `axiom` declaration, no `sorry` or `admit`, and no `PaperLib.Meta` import.

## Appendix B. TauCeti modules imported by the closure (141)

`ours` means the same path exists in `/home/rms/Math/formal-workshop/tau-track/.lake/packages/TauCeti` at `0ebf08ec`. "changed" is `git diff --numstat d91980bd HEAD`.

| TauCeti module (TauCeti.…) | at PaperLib pin d91980bd | same path in our 0ebf08ec | changed since pin (+/−) | needed by |
|---|:-:|:-:|---|---|
| Analysis.Analytic.Order | yes | yes | +147/−55 |  |
| Analysis.Complex.CanonicalProduct.ElementaryFactor | yes | yes | +206/−18 | d |
| Analysis.Complex.GrowthOrder | yes | yes | +74/−1 | a–c |
| Analysis.Complex.GrowthOrder.Exponential | yes | yes | unchanged | d |
| Analysis.Complex.GrowthOrder.Logarithmic | yes | yes | +85/−2 | d |
| Analysis.Complex.GrowthOrder.Zero.Summability | yes | yes | +18/−0 | d |
| Analysis.Complex.PhragmenLindelof.VerticalStrip | yes | yes | +44/−0 | d |
| Analysis.Contour.Curve.Rectangle | yes | yes | +60/−2 | d |
| Analysis.Contour.Residue.Basic | yes | yes | +46/−0 | d |
| Analysis.Contour.Residue.Cycle | yes | yes | +43/−38 | d |
| Analysis.Contour.Residue.LogDeriv | yes | yes | +14/−1 | d |
| Analysis.Contour.Winding.Number.Rectangle | yes | yes | +13/−17 | d |
| Analysis.Fourier.ChangeOfVariables | yes | yes | +166/−62 | a–c |
| Analysis.MellinTransform | yes | yes | +89/−17 | a–c |
| Analysis.Meromorphic.Counting.Basic | yes | yes | +62/−11 | d |
| Analysis.SpecialFunctions.Gamma.LogDeriv | yes | yes | +33/−15 | a–c,d |
| Analysis.SpecialFunctions.Gamma.SectorialDigamma | yes | yes | +148/−214 | d |
| Analysis.SpecialFunctions.Gamma.Stirling.Basic | yes | yes | +180/−229 | d |
| Analysis.SpecialFunctions.Gamma.Vertical | yes | **no** | split into a directory |  |
| Analysis.SpecialFunctions.Log.NegLogOneSub | yes | yes | +26/−2 |  |
| Analysis.SpecialFunctions.Log.OneDivSub | yes | yes | unchanged | a–c,d |
| Analysis.SpecialFunctions.Pow.Complex | yes | yes | +731/−32 | a–c |
| FieldTheory.Normal.Embeddings | yes | yes | unchanged |  |
| GroupTheory.Abelianization.Basic | yes | yes | unchanged | a–c,d |
| GroupTheory.Coset.Fiber | yes | yes | +92/−11 |  |
| GroupTheory.FiniteAbelian.CharacterOrthogonality | yes | yes | unchanged | d |
| GroupTheory.SpecificGroups.Cyclic.Dual | yes | yes | unchanged | d |
| NumberTheory.ArithmeticDirichletSeries.AbelSummation | yes | yes | +1/−1 |  |
| NumberTheory.ArithmeticDirichletSeries.Cancellation.Nonvanishing | yes | yes | +5/−5 | a–c,d |
| NumberTheory.ArithmeticDirichletSeries.Convergence | yes | yes | +4/−4 | d |
| NumberTheory.ArithmeticDirichletSeries.Convolution.Analytic | yes | yes | +1/−1 |  |
| NumberTheory.ArithmeticDirichletSeries.Convolution.Basic | yes | yes | +4/−4 |  |
| NumberTheory.ArithmeticDirichletSeries.Convolution.Multiplicative | yes | yes | unchanged |  |
| NumberTheory.ArithmeticDirichletSeries.Counting | yes | yes | +28/−27 |  |
| NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible | yes | yes | +15/−4 | d |
| NumberTheory.ArithmeticDirichletSeries.Estimates | yes | yes | +75/−7 | a–c,d |
| NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic | yes | yes | +1/−8 |  |
| NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Basic | yes | yes | unchanged | a–c,d |
| NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic | yes | yes | +18/−6 |  |
| NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Deriv | yes | yes | unchanged | d |
| NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.PrimeSum | yes | yes | +2/−1 | d |
| NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.VonMangoldtCoeff | yes | yes | +30/−1 | d |
| NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict | yes | yes | unchanged |  |
| NumberTheory.ArithmeticDirichletSeries.EulerProduct.ThreeFourOne | yes | yes | +113/−18 |  |
| NumberTheory.ArithmeticDirichletSeries.HigherPrimePowers | yes | yes | unchanged |  |
| NumberTheory.ArithmeticDirichletSeries.NormCoeff | yes | yes | +70/−63 | a–c |
| NumberTheory.ArithmeticDirichletSeries.Prime.Boundary | yes | yes | unchanged |  |
| NumberTheory.ArithmeticDirichletSeries.Prime.DedekindZeta | yes | yes | unchanged |  |
| NumberTheory.ArithmeticDirichletSeries.Prime.IdealZetaSum | yes | yes | +22/−1 | d |
| NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem | yes | yes | +22/−0 | d |
| NumberTheory.ArithmeticDirichletSeries.Prime.Psi | yes | yes | +32/−8 |  |
| NumberTheory.ArithmeticDirichletSeries.Regroup | yes | yes | +14/−13 | a–c |
| NumberTheory.ArithmeticDirichletSeries.ResidueDegree | yes | yes | +39/−15 | d |
| NumberTheory.ArithmeticDirichletSeries.Trivial | yes | yes | +68/−20 |  |
| NumberTheory.ArithmeticDirichletSeries.VonMangoldt | yes | yes | +9/−0 | d |
| NumberTheory.Chebotarev.Density.SplitsCompletely | yes | yes | unchanged | a–c,d |
| NumberTheory.Chebotarev.GaloisCharacter.Cyclotomic.Series | yes | yes | +6/−5 | a–c,d |
| NumberTheory.Chebotarev.GaloisCharacter.Orthogonality | yes | yes | unchanged | a–c,d |
| NumberTheory.Chebotarev.PrimeCounting.Consistency | yes | yes | unchanged | d |
| NumberTheory.Chebotarev.PrimeCounting.FrobeniusPrimeCount | yes | yes | unchanged | d |
| NumberTheory.Chebotarev.RamifiedPrimes | yes | yes | +12/−2 |  |
| NumberTheory.ClassFieldTheory.ClassFields.CyclotomicLevel | yes | yes | +1/−2 | a–c,d |
| NumberTheory.ClassFieldTheory.ClassFields.RayClassField | yes | yes | +401/−4 | d |
| NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field | yes | yes | +13/−5 | a–c,d |
| NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.ConductorDiscriminant | yes | yes | +51/−0 | a–c,d |
| NumberTheory.DirichletCharacter.LFunction.Bounds | yes | yes | +124/−56 |  |
| NumberTheory.DirichletCharacter.PartialSum | yes | yes | +133/−1 |  |
| NumberTheory.EffectiveBounds.Regulator | yes | yes | unchanged |  |
| NumberTheory.EffectiveBounds.WorkedExamples | yes | yes | unchanged | d |
| NumberTheory.LFunctions.Data.Growth | yes | yes | unchanged | a–c |
| NumberTheory.LFunctions.DedekindZeta.Basic | yes | yes | +22/−0 | a–c,d |
| NumberTheory.LFunctions.DedekindZeta.Quadratic | yes | yes | +1/−1 | d |
| NumberTheory.LFunctions.DedekindZeta.UnitQuotient | yes | yes | +150/−135 | a–c |
| NumberTheory.LFunctions.Dirichlet.Basic | yes | yes | unchanged | a–c,d |
| NumberTheory.LFunctions.GammaFactor.Basic | yes | yes | +80/−1 | a–c,d |
| NumberTheory.LFunctions.GammaFactor.Order | yes | yes | +7/−1 | a–c,d |
| NumberTheory.LFunctions.Hecke.Basic | yes | yes | +6/−2 | a–c,d |
| NumberTheory.LFunctions.Hecke.EulerCorrection | yes | **no** | split into a directory | a–c,d |
| NumberTheory.LFunctions.Hecke.Primitive | yes | **no** | split into a directory | a–c,d |
| NumberTheory.LFunctions.PrimeIdealBoundary | yes | yes | unchanged |  |
| NumberTheory.LFunctions.Theta.Decay | yes | yes | +1/−1 | a–c |
| NumberTheory.LFunctions.Theta.GammaIntegral | yes | yes | +11/−39 | a–c |
| NumberTheory.LFunctions.Theta.Inversion | yes | yes | +38/−4 | a–c |
| NumberTheory.LFunctions.Theta.Mellin.Kernel | yes | yes | +30/−8 |  |
| NumberTheory.LFunctions.Theta.Surface.Invariance | yes | yes | unchanged | a–c |
| NumberTheory.LFunctions.Theta.Surface.Volume | yes | yes | +7/−7 | a–c |
| NumberTheory.LFunctions.Theta.UnitFundamentalDomain | yes | yes | +28/−7 | a–c |
| NumberTheory.LFunctions.Zeros.Completion.Basic | yes | yes | +115/−15 | d |
| NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Zeros | yes | yes | +120/−16 | a–c,d |
| NumberTheory.LFunctions.Zeros.Completion.FiniteOrder | yes | yes | +11/−1 | a–c,d |
| NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic | yes | yes | +64/−1 | d |
| NumberTheory.LSeries.Landau | yes | **no** | split into a directory |  |
| NumberTheory.LSeries.MellinGrowth | yes | yes | +391/−91 | a–c,d |
| NumberTheory.LSeries.RiemannZeta | yes | **no** | split into a directory |  |
| NumberTheory.LSeries.SmoothedSum | yes | **no** | split into a directory |  |
| NumberTheory.LSeries.SumCoeff | yes | yes | +44/−6 |  |
| NumberTheory.LSeries.WienerIkehara.SharpCutoff | yes | yes | +43/−189 |  |
| NumberTheory.LocalField.Uniformizer | yes | yes | +121/−3 |  |
| NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization | yes | yes | +77/−18 | a–c,d |
| NumberTheory.NumberField.CanonicalEmbedding.IdealLattice | yes | yes | +24/−0 | a–c |
| NumberTheory.NumberField.CanonicalEmbedding.UnitAction | yes | yes | +16/−2 | a–c |
| NumberTheory.NumberField.DedekindZeta | yes | yes | +1/−6 | a–c,d |
| NumberTheory.NumberField.FinitePlace.Basic | yes | yes | +92/−11 |  |
| NumberTheory.NumberField.FixedField | yes | yes | unchanged |  |
| NumberTheory.NumberField.Frobenius.DecompositionGroup | yes | yes | +66/−28 |  |
| NumberTheory.NumberField.Frobenius.FixedField.Inertia | yes | yes | unchanged |  |
| NumberTheory.NumberField.Frobenius.Tower | yes | yes | +99/−54 |  |
| NumberTheory.NumberField.Global.HeckeCharacter.BaseChange | yes | yes | +15/−15 | a–c,d |
| NumberTheory.NumberField.Global.HeckeCharacter.Dirichlet | yes | yes | +2/−4 | a–c,d |
| NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent | yes | yes | +83/−1 | a–c,d |
| NumberTheory.NumberField.Global.HeckeCharacter.Ideal | yes | yes | +60/−55 |  |
| NumberTheory.NumberField.Global.HeckeCharacter.InfinityType | yes | yes | +44/−40 |  |
| NumberTheory.NumberField.Global.HeckeCharacter.UnitCompatibility | yes | yes | +79/−70 |  |
| NumberTheory.NumberField.Global.Ideles.Norm.Basic | yes | yes | +20/−14 |  |
| NumberTheory.NumberField.Global.RayClass.Basic | yes | yes | +35/−3 |  |
| NumberTheory.NumberField.Global.RayClass.Character.Cancellation | yes | yes | +80/−6 | a–c,d |
| NumberTheory.NumberField.Global.RayClass.Exact | yes | yes | +43/−12 |  |
| NumberTheory.NumberField.Global.RayClass.Finite | yes | yes | +2/−2 | a–c |
| NumberTheory.NumberField.Global.RayClass.Modulus | yes | yes | +136/−13 |  |
| NumberTheory.NumberField.Global.RayClass.Rat | yes | yes | +159/−70 | d |
| NumberTheory.NumberField.Ideal.IntegersRat | yes | yes | +34/−5 |  |
| NumberTheory.NumberField.Inertia | yes | yes | +1/−1 |  |
| NumberTheory.NumberField.LocalGlobal.Different.Permutation | yes | yes | unchanged |  |
| NumberTheory.NumberField.Quadratic.Units | yes | yes | unchanged |  |
| NumberTheory.NumberField.ResidueDegree | yes | yes | +51/−1 |  |
| NumberTheory.NumberField.SplittingField | yes | yes | unchanged |  |
| NumberTheory.NumberField.Units.Dirichlet | yes | yes | +60/−3 |  |
| NumberTheory.NumberField.Units.Regulator.Basic | yes | yes | unchanged |  |
| NumberTheory.NumberField.WorkedExamples.SqrtNegFive.ClassNumber | yes | yes | +13/−1 | d |
| NumberTheory.RamificationInertia.DoubleCoset.Invariant.DecompositionOrbits | yes | yes | +80/−22 |  |
| NumberTheory.RamificationInertia.HilbertTheory.NormalClosure | yes | yes | unchanged |  |
| RepresentationTheory.CharacterTable.ClassFunction | yes | yes | +74/−20 |  |
| RepresentationTheory.CharacterTable.VirtualCharacter | yes | yes | +117/−22 |  |
| RepresentationTheory.Induction.Brauer.Induction | yes | yes | unchanged |  |
| RepresentationTheory.Induction.ClassFunction | yes | yes | +94/−8 |  |
| RepresentationTheory.Induction.FrobeniusReciprocity | yes | yes | +7/−6 |  |
| RepresentationTheory.Induction.Monomial | yes | yes | +2/−1 |  |
| RepresentationTheory.Induction.Spanning | yes | yes | +5/−12 |  |
| RepresentationTheory.LinearCharacter.Basic | yes | yes | +118/−19 |  |
| RingTheory.DedekindDomain.AdicValuation.Completion | yes | yes | +126/−18 |  |
| RingTheory.DedekindDomain.Ideal.Basic | yes | yes | +83/−0 |  |

## Appendix C. Working files (not kept)

These lived in the session scratchpad on 6 Dec 2026 and were not copied into the repository. To rebuild them, re-fetch the sources at commit `91adefe646` with `gh api repos/google-deepmind/formal-papers/contents/<path>?ref=<sha>`.

- `src/PaperLib/**`: the fetched PaperLib sources (163 modules: 53 in the Hecke closure, 110 more in the IdelicZeta closure; plus `Meta/Megatheorem.lean` and `Meta/Attributes.lean`).
- `closure_master.json`, `closure_RayClassAnalytic.json`, `closure_ExplicitFormula.json`, `closure_HeckeMaster.json`, `closure_Hadamard.json`, `closure_idelic.json`: the closure walks (modules, imports, line counts, hits).
- `lean-toolchain`, `lake-manifest.json`, `lakefile.toml`: PaperLib's pins.
- `tauceti_exist.txt`, `tauceti_diff_numstat.txt`, `tauceti_decl_diff.txt`: the TauCeti comparison.
- `tools/closure.py`, `tools/drift.py`: the scripts.
