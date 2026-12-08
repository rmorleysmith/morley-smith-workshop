# CS-PSISQ-FE: the functional equation of `L(f₁₆ ⊗ f₂₇, s) = L_K(Ψ², s)`

Construction sheet for STRUCTURES 1.204's open item: the functional equation `s ↦ 5 − s` of
`L(s) := L(f₁₆ ⊗ f₂₇, s) = L_K(Ψ², s)` (`RankinPsiSq.LRS`), with continuation to `ℂ`. Here
`K = ℚ(ζ₁₂)` (`Kz`), `Ψ = αβ`, `α = ψ_i ∘ N_{K/ℚ(i)}` and `β = ψ_ρ ∘ N_{K/ℚ(ρ)}`.

## 1. Library listing (8 Dec 2026, 18:42 UTC)

TauCeti at the pin `0ebf08ec8a2f791cb80fa2005a6d3d923eb5a571`. Mathlib at the project's pin. The
corpus is `tau-track/TauTrack`. `morley-smith-formal` was searched with `git grep` at `origin/main`
after a fetch. Octo was queried with scope `everything`.

| Where | Listed or grepped | Result |
| --- | --- | --- |
| TauCeti `NumberTheory/LFunctions/Grossencharacter/` | `ls`: Basic, Compatibility, Conductor, FiniteCharacter, GaussSum, Harmonic, Inverse, MellinKernel/, Theta, Theta/ | the structure `Grossencharacter K 𝔪`, theta series, Mellin kernel, Gauss sums; no functional equation |
| TauCeti `NumberTheory/LFunctions/Continued/FunctionalEquation.lean` | header | transfers an assumed functional equation of a completed record to the continued function; proves none |
| TauCeti `NumberTheory/LFunctions/Hecke/` | `ls` | ray class characters (finite order) only |
| TauCeti `NumberTheory/NumberField/Global/HeckeCharacter/` | `grep "def .*: HeckeCharacter"`, `"∃ χ : HeckeCharacter"`, `ofIdeal` | constructors: `ofRayClassCharacter` (finite order), `normCharacter`, `normPow`, `baseChange`, `unitaryPart`; existence only for Dirichlet characters over `ℚ`; **no constructor from an ideal character with a nonzero infinity type** |
| TauCeti `Global/HeckeCharacter/Splitting.lean` | header | splitting characters of CM fields (weight `±1` per place, unitary); none exists for `ℚ(i)`; not constructed |
| TauCeti `main` (upstream) | GitHub API, 8 Dec 2026 | newest Grössencharakter file `Conjugate.lean`; no functional equation |
| Mathlib | `NumberTheory/NumberField/HeckeLFunction.lean` | `restrict`, `localValue`, `localPolynomial`; no functional equation |
| corpus S75 | `HeckeThetaInversion`, `HeckeKernelFE`, `HeckeUnfolding`, `HeckeRayClassSum`, `HeckeRayXi` | **Hecke's functional equation for every `χ : Grossencharacter K 𝔪` with `ε(χ) = 0`, any infinity type**: `heckeXi`, `heckeXi_eq_of_one_lt_re`, `differentiable_heckeXi`, `heckeXi_one_sub`, `norm_heckeXiRoot`; the only instance built is `rayGrossencharacter` (finite order) |
| corpus S41, S62 | `HeckeCharacterPID`, `HeckeBridge` | `ψ_i` on generators; `HeckeBridge` records "the idelic form of `ψ` is still open" |
| corpus `HodgeRho` | `PsiCross`, `FourfoldEdge`, `RankinPsiSq` | `psiC`, `psiCHom`, `heckePsiSq`, `LRS`, `rsAF`, `normCoeff_psiSq_eq_rsAF` |
| `morley-smith-formal` `origin/main` | `git grep "HeckeCharacter\|Grossencharacter\|IdeleClassGroup" -- '*.lean'` | `HeckeCharacters/Gauss*.lean`: Hecke's lattice proof for `ℤ[i]` only (`GaussPowerL`, `GaussPsiL`); no idele class characters |
| octo (`everything`) | "construct idele class character from ideal character with algebraic infinity type …" | Mathlib's `IdeleClassGroup.ofCompletion` and similar; no constructor |

So the functional equation exists in general, in S75. The missing object is an idelic presentation
of `Ψ²`, a `Grossencharacter Kz 𝔪`. No library builds an idele class character with a nonzero
infinity type from ideal data.

## 2. Objects

* `K = ℚ(ζ₁₂)`. `𝓞_K` is a PID (the corpus uses `Submodule.IsPrincipal.generator`) and `|d_K| = 144`.
  The infinite places are `w₁ = {σ₁, σ₁₁}` and `w₂ = {σ₅, σ₇}`.
* `2𝓞 = 𝔭₂²` and `3𝓞 = 𝔭₃²`, with `N𝔭₂ = 4` and `N𝔭₃ = 9` (`e = f = 2` at both primes).
* `𝔪 = (6) = 𝔭₂²𝔭₃²`, with no infinite part. It is the conductor of `Ψ²`:
  * `ψ_i²` has conductor `(2) = (1 + i)²` (level `16 = 4 · 4`), and `K/ℚ(i)` is unramified above `2`;
  * `ψ_ρ²` has conductor `(3) = (√−3)²` (level `27 = 3 · 9`), and `K/ℚ(ρ)` is unramified above `3`;
  * base change along an unramified extension keeps the local conductor exponent.

  So `|d_K| N𝔣 = 144 · 1296 = 432²`, the Rankin–Selberg conductor `16² · 27²`.
* `Ψ²((x)) = psiC(x)²`. For `x ≡ 1 mod 6`, `Ψ²((x)) = σ₁(x)⁴σ₅(x)²σ₇(x)²`: `N_{K/ℚ(i)}x ≡ 1 mod 2`
  gives `ψ_i(·)² = (·)²`, and `N_{K/ℚ(ρ)}x ≡ 1 mod 3` gives `ψ_ρ(·)² = (·)²`.
* `Ψ₀² = Ψ²/N²`. It is unitary and algebraic, with infinity type `n = ±(2, −2, 0, 0)` on
  `(σ₁, σ₁₁, σ₅, σ₇)`; the sign follows TauCeti's convention.
  * The harmonic exponents are `P_{w₁} = 4` and `P_{w₂} = 0`, so `Tr p = 4 ≠ 0` and `ε(χ) = 0`.
  * At `w₂`, `Ψ²` is `|z|⁴`, a norm power with no angular part.
* `χ : Grossencharacter Kz (6)` presents `Ψ₀²`. Its `L(s, χ_u)` is `L_K(Ψ², s + 2)`.
* The completed function is `Λ(s) := heckeXi χ d (s − 2) = 432^{s−2} Γ_ℂ(s) Γ_ℂ(s − 2) L(s)`, by
  `mellinConst_eq` with `P_{w₁}/2 = 2`. This is the Rankin–Selberg gamma factor for weights `3, 3`.
* The target statement: `Λ` is entire, and `Λ(5 − s) = W Λ(s)` with `W = ±1`.

## 3. Interactions: the chain

1. **Constructor (new, general).** For a number field `K` with no real places, the input is:
   * a modulus `𝔪`;
   * a hom `Ψ : idealsPrimeTo 𝔪 →* ℂˣ` with `|Ψ| = 1`;
   * `n : AlgebraicInfinityType K` with `n(σ̄) = −n(σ)`;
   * ray compatibility: `Ψ((β)) = ∏_σ σ(β)^{∓n(σ)}` for `β ≡ 1 mod^× 𝔪`.

   The output is a `Grossencharacter K 𝔪`.
   * The template is TauCeti's `rayClassQuotient` (`Ideles/Ray/ClassQuotient.lean`). On
     `ideleCongrOneSubgroup 𝔪`, set `x ↦ Ψ(ideal of x_f) · ∏_σ σ(x_∞)^{±n(σ)}`. Then move every
     idele into that subgroup by `exists_unitEmbedding_mul_mem_ideleCongrOneSubgroup`, and descend
     along `Kˣ` by ray compatibility.
   * Continuity: on an open subgroup the character is the archimedean factor.
   * The fields are `eq_one_of_mem`, `agreesOnIdentityComponent` and `realParity_eq` (vacuous).
     Then `unitaryWeight := Ψ` extended by `0`, with `unitaryWeight_eq_zero` and
     `unitaryWeight_apply`: the shift is `0`, so `unitaryPart = χ`.
2. **The instance `Ψ₀²` over `Kz`, `𝔪 = (6)`.**
   * Extend `psiCHom² / N²` to fractional ideals prime to `6`.
   * Ray compatibility: for `x, y` prime to `6` with `x ≡ y mod 6`, `psiC(x)² alg(y) = psiC(y)² alg(x)`.
3. **Weight bridge.**
   * `χ.toHeckeCharacter.unitaryIdealWeight = Ψ₀²` on ideals prime to `6`, and `0` at `𝔭₂` and
     `𝔭₃`. The second part needs ramification at both primes, which is exactness of the conductor.
   * Then `normCoeff`, at `n`, is `rsAF(n)/n²`, and `LSeries(…)(s − 2) = LRS(s)` on `Re s > 3`.
4. **S75 gives the result.**
   * `Λ` is entire (`differentiable_heckeXi`).
   * `L = Λ ·` (reciprocal gamma factor) is entire and agrees with `LRS` on `Re s > 11/4`.
   * `Λ(5 − s) = W conj Λ(s̄)` (`heckeXi_one_sub`), with `|W| = 1` (`norm_heckeXiRoot`).
   * The coefficients are real (`rsAF` is integral), so `conj Λ(s̄) = Λ(s)`. This holds on
     `Re s > 3` and then everywhere by the identity theorem. Hence `W = ±1`.

## 4. What is missing

* **M1, the constructor.** This is the main new work, an estimated 500–800 lines.
  * `agreesOnIdentityComponent` needs TauCeti's `infiniteComponent` and `toContinuous` conventions
    (`complexExponent = n σ + n σ̄`, `complexAngularFrequency = n σ − n σ̄`).
  * `unitaryWeight_apply` needs the finite component at a uniformizer outside `𝔪`. TauCeti has
    the analogue for ray classes (`rayClassQuotient_ofAdicCompletion_of_isUniformizer`).
* **M2.** Extend `psiCHom` (integral ideals) to a group hom on the fractional ideals prime to `6`.
* **M3, exact conductor at `𝔭₂` and `𝔭₃`.** Otherwise the primitive `L(s, χ_u)` carries Euler factors
  at `2` or `3` that `L_K(Ψ², s)` lacks.
  * The check is local: one explicit unit at each prime on which the finite component is not `1`.
  * The units are global `γ ≡ 1` at the other prime, read through `psiC`.
* **M4, the sign of `W`.** The chain gives `W = ±1` only. The value is
  `heckeXiRoot χ d = W(χ, y₀) χ_u(y₀ 𝔣 𝔡)`, through TauCeti's Gauss sum `τ(χ, y₀)` modulo `(6)`. It
  is a separate finite computation.

Routes not taken:

* **(a) Rankin–Selberg unfolding at level `432`.** It needs the weight-`3` forms with nebentypus
  as forms on `Γ₀(16)` and `Γ₀(27)`, and the real-analytic Eisenstein series of level `432` with
  character `χ₁₂`, with its functional equation. The corpus has neither at this level, and the
  route is longer than M1–M3.
* **(b) Hecke's theta proof written out for `ℚ(ζ₁₂)`.** S75 already proves it for every `K` and
  every infinity type with `ε = 0`. Writing it out again for `Kz` would duplicate about 4,000 lines.

The constructor in M1 is general. It gives `ψ_i`, `ψ_ρ`, `Ψ`, `Ψ²` and the central object
`L(H²/ℚ(i))` idelic presentations, and through S75 their functional equations. It closes S62's
"idelic form of `ψ`" item.

## 5. What to read

* TauCeti `Global/Ideles/Ray/ClassQuotient.lean`, the template for the descent.
* TauCeti `Ideles/Congruence.lean` (`ideleCongruenceSubgroup`, `ideleCongrOneSubgroup`) and
  `Ideles/FiniteIdeal.lean`.
* TauCeti `Global/HeckeCharacter/` files `InfinityType`, `FiniteComponent`, `Shift` (`shift`,
  `unitaryPart`), `UnitaryWeight` (`unitaryIdealWeight`) and `Ideal`.
* TauCeti `LFunctions/Grossencharacter/Basic.lean`: the structure, and `ofRayClassCharacter` as an
  instance template.
* S75 `HeckeRayXi.lean` (`heckeXi` API) and `HeckeUnfolding.lean` (`mellinConst_eq`).
* HodgeRho `PsiCross` (`psiC`, `psiCHom`, `chiI`, `chiR`), `FourfoldEdge` (`heckePsiSq`) and
  `RankinPsiSq` (`LRS`, `rsAF`).
* Classical sources:
  * E. Hecke, Math. Z. 1 (1918) and 6 (1920);
  * J. Neukirch, *Algebraic Number Theory*, VII §6 (Hecke characters from ideal data, (6.1)–(6.2));
  * J. Tate, thesis, §3;
  * W.-C. W. Li, *L-series of Rankin type and their functional equations*, Math. Ann. 244 (1979),
    for the sign.

## Status at stop (8 Dec 2026)

M2, M3 and the functional equation with `W = ±1` are committed (86663ec). M4 (`W = +1` exactly)
is under way and nothing from it is committed.

* Done:
  * `tau-track/TauTrack/HodgeRho/PsiSqResidue.lean` builds with no warnings and is not yet in
    `TauTrack.lean`. It contains `chiI_sq` (`χ_i(g)² = ± g²`, `+` iff `Im g` is even),
    `w24_sixteen`, `rhoSq` and `chiR_sq` (`χ_ρ(g)² = ρ^k g²`, `k` read off from `Re g`,
    `Im g` mod 3).
  * The calibration scripts were moved to `scripts/numerics/m4_root_number.py` and
    `scripts/numerics/m4_gauss_sum.py`. They are calibration only; their output is 864 units and
    `τ = 36`.
* Not started in Lean, but the plan is checked numerically:
  * `psiC_sq_coord`: `Ψ(π)² = sgnI · rhoSq · τ₁⁴τ₅²τ̄₅²`.
  * The residue character at `mk (coord c)`:
    * `sgnI · rhoSq` when `normC c` is prime to 6;
    * `0` otherwise, with `coord c = 0` handled through `𝔣 ≠ ⊤`.
    * Route: `finiteCharacter_eq_residueCharacter`, `finiteCharacter_apply_of_algebraMap_eq`,
      `unitaryIdealWeight_psiSq`, `psiZero_apply`, `idealShift = 2` and
      `coe_embeddingCharacter_infTypeSq`.
  * `y₀ = (1 − 2ζ²)/36`:
    * `𝔡 = (4ζ³ − 2ζ)` from `conductor_mul_differentIdeal`, with
      `minpoly ℤ ζ = X⁴ − X² + 1`;
    * `y₀ · 6 · δ = ζ` gives `y₀𝔣𝔡 = 1`;
    * `Tr(y₀ · coord c) = c₂/6` via `Algebra.coe_trace_int` and `leftMulMatrix_coord`.
  * Independence: `heckeXi d' = heckeXi d` by the identity theorem; then `heckeXi_one_sub` at
    `s = 2` gives `heckeXiRoot d' = rootNumberRS`.
  * Reduction to `W = τ/36`:
    * `rootIdeal d' = ⊤`;
    * `harmonicDegree = 4`;
    * the harmonic factor is `φ(y₀)⁴ = 9/36⁴` for every embedding `φ`.
  * The Gauss sum:
    * sum over `ZMod 6 × ZMod 6 × ZMod 6 × ZMod 6` through `p ↦ mk (coord p.val)`;
    * term `ω₆^(sE + tE + c₂)` on the units;
    * evaluate in the basis `{1, ω₆}` by `decide +kernel`, in six blocks indexed by `c₀`.
    * Expected block sums `(A, B)`:

      | `c₀` | 0 | 1 | 2 | 3 | 4 | 5 |
      |---|---|---|---|---|---|---|
      | `(A, B)` | `(12, −12)` | `(0, 0)` | `(0, 12)` | `(0, 0)` | `(24, 0)` | `(0, 0)` |
* Next step: `psiC_sq_coord` and the residue-character lemmas in `PsiSqResidue.lean`, then the
  `y₀`/different file, then the Gauss-sum decide blocks (measure the memory of one block first),
  then `HodgeRho/RankinPsiSqSign.lean` with `rootNumberRS = 1` and `Λ(5 − s) = Λ(s)`. After M4,
  the next item is fixed2.
