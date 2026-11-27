# S55 progress: Hecke on the boundary

Plan: `docs/S55-PLAN.md`.

## The owner's words

- **27 Nov 2026, to the main session** (the question): "Yes the picture is good! It begs the question though, how
  does this match up with hecke recursion in our level 11 newform? I would you suggest you plan out the implications
  here from a high level, I'll review and then we'll see you off to fill in the formalisations - does that sound ok?"
- **27 Nov 2026, to the main session** (on the plan): "Yes, go ahead"
- **27 Nov 2026, to the main session** (quoting my report of step 7): "E₁₂ at λ = −250/441 is script only; it needs
  Δ = (E₄³ − E₆²)/1728, which I could not locate in the libraries ? Seriously? We're building off the modular
  discriminant right now with the eta function, and you couldn't find that?!"
- **27 Nov 2026, to the main session**: "I'm not letting that slip, please go back through your work and make sure
  you've not made any similar mistakes."
- **27 Nov 2026, to the main session** (after the audit): "Good, stop creating walls for us please. Assume there are
  no walls until one presents itself, or ask me before declaring a wall. Continue please, and if we don't have these
  things anywhere, I'd suggest we create them using our approach."

## Steps 1, 2 and 5: `a_p ≡ 1 + p` modulo the torsion (27 Nov 2026)

`[Lean]` `tau-track/TauTrack/S55/TorsionCongruence.lean`. Standard axioms; no `sorry`, `axiom` or `native_decide`.

- `modularity_mod_five`: **`a_p(11a1) ≡ a_p(η(z)²η(11z)²) (mod 5)` for every prime `p ≠ 11`, with no modularity
  input.** The curve side is the point of order 5 (`ElevenFive/Torsion.lean`), the form side is the Eisenstein
  congruence (`ElevenFive/Congruence.lean`); each gives `1 + p`.
- `frobenius_poly_mod_five`: `X² − a_pX + p ≡ (X − 1)(X − p) (mod 5)`. The bulk polynomial is the boundary
  polynomial modulo 5.
- Level 32: `four_dvd_card_curve32` (`4 ∣ p + 1 − a_p` at every odd prime), `eight_dvd_card_curve32` (`8 ∣` at
  `p ≡ 1 (mod 4)`), and `coeff_eta32Series_modEq`: **`c_p(η(4z)²η(8z)²) ≡ 1 + p (mod 4)`**.
- Level 27: `three_dvd_card_curve27` (`3 ∣ p + 1 − a_p` at every prime `p ≠ 3`), `nine_dvd_card_curve27` (`9 ∣` at
  `p ≡ 1 (mod 3)`).
- Hodge: `coeff_eta16Series_modEq`: **`c_p(η(4z)⁶) ≡ 2p (mod 16)`** at `p ≡ 1 (mod 4)`.

The moduli 5, 4, 3 are the orders of the cuspidal groups cut out by eta quotients at levels 11, 32, 27
(`s54_cusp_torsion.py`).

## Step 4: one recursion, two systems of eigenvalues (27 Nov 2026)

`[Lean]` `S55/BoundaryRecursion.lean`, standard axioms.

- `sigmaStar_prime_pow`: **the boundary recursion** `σ*(p^{r+2}) = (1 + p)·σ*(p^{r+1}) − p·σ*(p^r)` for `p ≠ 11`.
- `sigmaStar_eleven_pow`: `σ*(11^r) = 1`. With the corpus's `newform11_eleven_pow'` (`a(11^r) = 1`):
  `newform11_eleven_pow_eq_sigmaStar`, **at the level itself the bulk and the boundary agree exactly**.
- `one_recursion`: for `p ≠ 11` the newform satisfies the recursion with `t_p = a_p` (the corpus's
  `newform11_prime_pow`), the Eisenstein coefficients with `t_p = 1 + p`, and `a_p ≡ 1 + p (mod 5)`.
- `five_dvd_manin_factor`: `5 ∣ 1 + p − a_p`.

The bulk half was already in the corpus (`LevelEleven/Basic.lean`). The plan listed it as to do: corrected here.

## Step 3: the Eisenstein series is the logarithmic derivative of the eta quotient (27 Nov 2026)

`[Lean]` `S55/EisensteinDlog.lean`, standard axioms.

- `u11 z = (η(z)/η(11z))¹²`, the function with divisor `5(0) − 5(∞)` (S48 7(b)).
- **`logDeriv_u11`: `u′(z)/u(z) = πi·(E₂(z) − 11·E₂(11z))`**, the right side being TauCeti's `correctedE2 11`. From
  Mathlib's `logDeriv_eta_eq_E2`.
- `coeff_zero_correctedE2_eq`: the constant term is `−10 = −2·5`.

In the variable `q`: `q·(d/dq) log u = −5 − 12·Σ σ*(n)qⁿ`. The `5` is the order of `u` at the cusp, the residue of
`dlog u` there: the contour integral around the cusp. So three statements that were separate are now joined in
Lean: the divisor `5(0) − 5(∞)` of the eta quotient (S48), the Eisenstein series whose coefficients obey the
boundary recursion (this file), and the congruence `a(n) ≡ σ*(n) (mod 5)` (S35(b)).

## Steps 6 and 7: already in the corpus (found 27 Nov 2026 while formalising)

- **Step 6** is `Manin/Level11.lean` `[Lean]`: the Hecke relation as an identity of functions, Manin's relation
  `(1 + p − a(p))·∫₀^{i∞} f = Σ_{b<p} ∫₀^{b/p} f`, `manin_mem_periodLattice11` (the left side is a period for every
  prime `p ≠ 11`), and `five_mul_L_eq`: `5·L(f, 1) = −2πi·(period of γ₀)`, at `p = 2`, where `1 + 2 − a(2) = 5`.
  With `five_dvd_manin_factor` the reading is complete in Lean: the Hecke representatives move the cusp `0` to the
  cusps `b/p` (the boundary is carried to the boundary), the factor `1 + p − a_p` is the difference between the
  boundary eigenvalue and the bulk eigenvalue, and it is divisible by 5 at every prime.
- **Step 7**: `RamanujanTau/Basic.lean` has `τ(n) ≡ σ₁₁(n) (mod 691)` with the Hecke recursion of `τ`
  (`ramanujanTau_prime_pow`) and `E₄³ = E₁₂ + (720 − 65520/691)Δ`; `ElevenFive/Congruence.lean` has the level-11
  form and says in its header that it is the analogue. The position of `E₁₂` on the line `E₄³ − λE₆²`
  (`λ = −250/441`) is `[Lean]`: `S55/LambdaLine.lean`, `E_twelve_eq : 691·E₁₂ = 441·E₄³ + 250·E₆²`, from the corpus's
  `E₄_cube_eq` and Mathlib's `ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq`, standard axioms. I first reported it as
  `[script]` because `Δ = (E₄³ − E₆²)/1728` was "not located in the libraries". It is in Mathlib
  (`NumberTheory/ModularForms/LevelOne/GradedRing.lean`), and in TauCeti in `q`-expansion form
  (`LevelOne/QExpansion.lean`); Mathlib defines `Δ` as `η²⁴`. See the audit below.

## Step 5, second half: the congruence against the gluing index (not matched)

`c_p(η(4z)⁶) ≡ 2p (mod 16)` is sharp: `c_p = 2p − 16k²` with `k` odd for `p ≡ 5 (mod 8)`. S48 stage 11(b) has
`Λ²ℤ⁴/(NS ⊕ T) ≅ (ℤ/2N)²`, that is `(ℤ/8)²` of order 64 at `N = 4`. The moduli 16 and 8 are not the same number,
and no statement linking them has been found. The conjecture of the plan, §3(g), stays open `[hand]`.

## Step 8: the walls (sheets)

- **Hecke on the cusps as divisors.** The corpus has no divisor class group of a modular curve, and neither does
  TauCeti at our pin or on `main` (checked in the audit below: `AlgebraicGeometry/ModularCurve/` has the moduli
  problems `[Γ₀(N)]`, `[Γ₁(N)]`, no Jacobian; `EisensteinIdeal/` has Mazur's index and, on `main` only, Eisenstein ideals
  of Hecke algebras). So "`T_p` multiplies the cusp class by `1 + p`" cannot be stated as such. Its substitute is Manin's relation above, which is in Lean.
  What would be needed for the statement itself: the Jacobian or `Pic⁰` of `X₀(11)`, and Hecke correspondences.
- **The valence formula: done** `[Lean]` (27 Nov 2026), `S55/ValenceLine.lean`, standard axioms. I first wrote "Not
  in Mathlib or TauCeti"; it is TauCeti's `valence_formula_weighted` (`LevelOne/ValenceFormula.lean`). On the line
  `f_λ = E₄³ − λE₆²` (`lineForm`), with `q`-expansion `(1 − λ) + (720 + 1008λ)q + …`:
  - `bulk_add_boundary_lineForm`: **(zeros in the bulk, weighted by `1/e_P`) + (order at the cusp) = 1** for every `λ`;
  - `bulk_lineForm_of_ne_one`: for `λ ≠ 1` the order at the cusp is 0 and the bulk carries all of it;
  - `bulk_lineForm_one`: at `λ = 1` (`f_1 = 1728Δ`) the order at the cusp is 1 and the bulk is empty;
  - `smul_lineForm_E_twelve`: `441·f_{−250/441} = 691·E₁₂`.
  This is the statement `s54_bulk_boundary.py` checked by a numerical contour integral.
- **How torsion moves when the bulk is changed** (the owner, 27 Nov). No sheet yet: the family `E₄³ − λE₆²` is
  Hecke-stable only at its two eigenforms. To be put to the owner: which change (level, twist, or a zero) is meant.

## Where S55 stands

Steps 1–5 are in Lean (5: the congruence; its comparison with S48 is open). Steps 6 and 7 were already in the corpus,
and the one missing piece of 7 (`E₁₂` on the `λ`-line) is now in Lean. Step 8: Hecke on cusp divisors is unbuilt
(no library has a Jacobian of a modular curve; per the owner's rule of 27 Nov it is to be built, not called a
wall), the valence formula is applied on the `λ`-line in Lean, and the owner's question (h) waits on him.
Nothing in S55 is conditional on a named input.

## Audit of my absence claims (27 Nov 2026, on the owner's instruction)

After the owner's two messages above I checked every "not in the libraries" claim and every `[memory]` label I wrote
in S54 and S55 against Mathlib, TauCeti at our pin `522d48f`, the file tree of TauCeti `main`, and the corpus. Method:
`ls -R` of each subject directory, then grep by meaning and by distinctive constants, then the file headers. Results:

**Claims that were false** (each corrected in place, marked with the date):

| claim | where it is | where I wrote the claim |
|---|---|---|
| `Δ = (E₄³ − E₆²)/1728` not located | Mathlib `ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq` (`LevelOne/GradedRing.lean`); TauCeti `LevelOne/QExpansion.lean` | S55 step 7; S54 Siegel–eta sheet |
| `Δ = η²⁴` "`[memory]`" | Mathlib's definition of `ModularForm.discriminant` (`Discriminant.lean`) | S54 Siegel–eta sheet |
| Jacobi's triple product in neither library | TauCeti `hasSum_qTheta_mul_tprod_one_sub_pow` (`Analysis/SpecialFunctions/JacobiTripleProduct.lean`) | S54 CS-C4-32 and C4 record, HODGE-STATUS §8, `S54/TripleFinite.lean` |
| the valence formula not in Mathlib or TauCeti | TauCeti `ModularForm.valence_formula` (`LevelOne/ValenceFormula.lean`), general level `Norm/Valence.lean` | S54 bulk/boundary; S55 step 8 |
| CS-C4-27 a wall ("neither is in the present machinery") | the triple product at general `w` and its cubic evaluations (TauCeti, `QPochhammer.lean`); Hecke–Schoeneberg and `Θ_{A₂}` (`ThetaSeries/GeneralLevel.lean`, `A2.lean`) | S54 CS-C4-27, status table |
| every date "28 Nov 2026" in S54, S55 and memory | all of this work is of 27 Nov 2026 (commits and clock) | S54-PROGRESS, S55-PLAN, S55-PROGRESS |

**Results I proved that a library already had, not cited when written** (now cited):

- `L(1, χ₋₄) = π/4`, `3√3·L(1, χ₋₃) = π`: TauCeti `DirichletCharacter.LFunction_one_eq_pi_div_four`,
  `LFunction_one_eq_pi_div_three_mul_sqrt_three` (`Cotangent.lean`), at our pin. Ours (`KroneckerCM`, `KroneckerRho`)
  come by another route, from the residue of the torus.
- Kronecker's first limit formula (K1): TauCeti `main`, PR #46034 of 26 Nov 2026,
  `UpperHalfPlane.tendsto_epsteinZeta_sub`, same route, from grh-lean; with Chowla–Selberg
  (`chowlaSelberg_classMean`), of which `kronecker_at_I`, `kronecker_at_rho` are the cases `D = 4, 3`. Not at our pin.
- `E₄(ρ) = 0`, `E₆(i) = 0` (marked `[memory]`): TauCeti `E₄_ρ`, `E₆_I` (`Analysis/Complex/ModularForms/LevelOne/JInputs.lean`).
- Wallis, Basel, the sine product (marked `[memory]`): Mathlib `Real.tendsto_prod_pi_div_two`, `hasSum_zeta_two`,
  `Complex.tendsto_euler_sin_prod`.
- The cuspidal orders 5 at 11 and 11 at 23 (script): TauCeti `cuspidalIndex` (`EisensteinIdeal/CuspidalIndex.lean`).

**S52, checked by a subagent and each citation confirmed by me in the source.** False, now corrected in place:
the Hecke operator on the integral symbols ("neither has it": TauCeti `periodMap_heckeTCuspNat`); `ℚ(∛2)` ("no file":
`CubeRootTwo.lean`, `GaloisGroups/Cubic.lean`); a correction of 27 Nov that said invariant theory had no symplectic
counterpart (`range_brauerActionSymp_two_eq_centralizer`) and called the orthogonal two-strand case a first
fundamental theorem; highest-weight theory for `sp₄` (`Algebra/Lie/HighestWeight/`); a stale pointer to a
`ℚ₅(∛5)` file as being about `ℚ(∛2)`. Standing: no squeeze lemma or index-1 selection in the corpus; no Hodge
structure on `⋀ᵏ` and no Hodge-class predicate; `dim S₂(Γ₀(37)) = 2` not in Lean (TauCeti has
`finrank_weight_two_Gamma0_prime` and, on `main`, the genus of `X₀(N)`, but not dim `S₂` = genus); no worked Vélu
identification; no Siegel distribution relation beyond the level-2 product; no skew Howe duality.

**Claims that stand** (checked in file contents at the pin, and by file name on `main`): no Jacobian or divisor class group of a modular curve; Hecke's
twisted theta series only on the imaginary axis (`Grossencharacter/Theta.lean`); no Hodge structure on an exterior
power; no Borwein cubic theta functions or quintuple product.

The cause was the same each time: I searched for the name I expected and did not list the directory, the rule already
in my notes since 17 Nov. From now on a claim of absence in these records names the directories listed and the date.
