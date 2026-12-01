# The June 2026 Fugue, re-checked against the workshop (1 December 2026)

**Scope.** The claims, conjectures and threads of the June 2026 files, as stated in the
October 2026 audit (`~/Math/Fugue/`, commit `2f0f621` of `~/Math`; mainly `02-threads/` and
`01-atlas/`) and in the frozen June originals (`hsln-archive/files/docs.zip`,
`math-connections.md`). Each claim is set against `formal-workshop` at `8124848`, against
`Formal/` (the public `fugue-formal`, whose `CORPUS-MAP.md` maps the October ledger to Lean), and
against TauCeti at our pin. Ledger row numbers (A1, C14, …) are those of
`Fugue/02-threads/evidence-ledger.md`.

**Grades.** **Lean**: a declaration found by `rg` and checked to exist, with standard axioms
only. **Script**: an asserting script in `scripts/`. **Reframed**: the June statement holds after
a stated change, or it is a classical theorem, named with its author. **Correction**: the June
wording is wrong or incomplete as stated. **Open**: not done. Absence claims are backed by the
listings in §13 (run 1 Dec 2026).

**What is not in June.** The ℚ(ζ₁₂) motive `P`, its Hecke character `ψ`, the forms `f₁`, `f₂` and
`L(P, s)` are workshop objects (S67–S69). June has only the abelian base: `χ₋₄`, `χ₋₃`, `ζ_{ℚ(i)}`,
`ζ_{ℚ(√−3)}`, twisting by Dirichlet characters, and the root-number parity lemma. §5–§6 trace how
those June pieces feed the S69 route.

---

## Summary

| # | June claim or thread (ledger row) | Status, 1 Dec 2026 | Evidence |
|---|---|---|---|
| 1 | `Θ_{E8} = E₄`; 240σ₃(n) (A1, A2) | Lean | `Fugue.thetaE8_eq_E₄`, `Fugue.reprCount_e8` (`Formal/Fugue/ThetaE8*.lean`) |
| 2 | Zeros of `E₄` are the orbit `SL₂(ℤ)·ρ`; `\|q\|` indexed by hexagonal norms (A3, A6, A10) | Lean | `E₄_eq_zero_iff`, `exists_E₄_zero_im_iff`, `exists_E₄_zero_im_eq_prime_iff` (`Zeros/`) |
| 3 | `E₄` is a Hecke eigenform with eigenvalue `σ₃(p)` (A5) | Lean | `heckeSeries_qExpansion_E` (`CauchyDirichlet/Hecke.lean`), TauCeti `heckeTLevelOne_E` |
| 4 | "Neuron count capped by Sturm bound" (A8) | June claim refuted; now via the valence formula in Lean | TauCeti `valence_formula_weighted`; `S55/ValenceLine.lean` |
| 5 | Two products on one carrier; `ζ∗μ = δ`, `log∗μ = Λ` (C1–C9) | Lean; terminology now Cauchy / Dirichlet algebra | `Fugue.cauchy_ne_dirichlet`, `not_ringEquiv_powerSeries`; `vonMangoldt_eq_logDeriv_zeta`, `bell_mul` |
| 6 | Multiplicative locus closed under `∗` "is" the Rankin–Selberg product (C11; composition §2.5) | **Correction** | Rankin–Selberg uses the pointwise product: `satake_product`, `rankin_local`, `rankin_local_P` (`S69/`); `Fugue.LSeries_sigma_mul_sigma` |
| 7 | Products of eigenforms (C12); Rankin–Cohen as the equivariant product | Refutation stands; bracket in Lean | `Fugue.discriminant_mul_E₄_not_multiplicative_eigenvalue`; `rankinCohenOne_E₄_E₆` |
| 8 | Eta quotient is a form on `Γ₀(N)` given two congruences and Ligozat (math-connections §1; C14) | **Correction**: the nebentypus is missing | TauCeti `etaQuotientCuspForm_mem_cuspFormCharSpace`; `eta26Char_eq`, `charF_eq` (`S69/`) |
| 9 | Eta quotients "lose … generic Hecke eigenforms" (math-connections §1) | Reframed | `eta26Form`, `f1Form` (`S69/`), `modularity_curve27`, `modularity_curve32` (`S54/`) |
| 10 | `η(z)²η(11z)²` is the newform of 11a1 (C16) | Partly: the newform and its FE are in Lean; modularity of 11a1 only mod 5 | `LevelEleven.exists_newform`, `ElevenFunctionalEquation.exists_newform_functional_equation`, `modularity_mod_five` |
| 11 | 11.4.a.a `≡ σ₃(n) − σ₃(n/11)` mod `(61, √3 − 8)` (C16b) | Script only | `scripts/explore/level11_congruence.py`; not in Lean (§13 [L3]) |
| 12 | `L(1, χ_D)` by the class number formula; `L(2, χ₋₄) = G` (D6, D7) | Lean | `LFunction_chiFour_one`, `LFunction_chiThree_one`, `LFunction_one_of_discr_eq_neg_seven`, `LFunction_one_sqrt_two`; `LFunction_chiFour_two_eq_deriv` |
| 13 | `ζ·L(χ₋₄) = ζ_{ℚ(i)}`, `ζ·L(χ₋₃) = ζ_{ℚ(√−3)}` (C6–C8, D8) | Lean, extended to ℚ(ζ₁₂) | `card_sq_add_sq`, `card_sq_sub_mul_add_sq`, `dedekindZeta_gaussian`, `dedekindZeta_eisenstein`, `dedekindZeta_twelve` |
| 14 | Twisting by a character: "machinery applies unchanged" (fig 39) | Reframed: twisting moves level, nebentypus and centre | S69: `f₁` at level 144 with `χ₁₂`, `f₂` at 12 with `χ₋₃`, `χ₋₄ = χ₁₂χ₋₃`; `psi_split` |
| 15 | `τ(n) ≡ σ₁₁(n)` mod 691; `τ` multiplicative (appendix A; triage §2) | Lean | `ramanujanTau_congr`, `ramanujanTau_isMultiplicative`, `ramanujanTau_modEq_of_leech`, `heckePoly_tau_mod_691`, `classNumber_sum_mod_691` |
| 16 | `w = −1 ⇒` central zero (number-theory C11) | Lean in June form; applied to `L(P, s)`; the FE of `L(P, s)` is open | `tateW_eq` (`Zeta12/TateGlobal.lean`), `forcedZeros_three`; PARI check printed only |
| 17 | BSD ranks 0–3 on five curves; 389a1 genuinely rank 2 (D16, D17) | Lean (algebraic ranks); analytic order ≥ 2 for 389a1 under a named modularity input | `finrank_point_curve37a1`, `finrank_point_curve389a1`, `finrank_point_curve5077a1`, `two_le_analyticOrder_389a1` |
| 18 | Symmetry alone does not force RH (D3, C14) | Script (certified off-line zero of an Epstein zeta) | `scripts/numerics/epstein_certified_zero.py`, `epstein_offline_zeros.py` (S42) |
| 19 | "The single open node is the positivity — which is RH" (H8); Hilbert–Pólya (H7) | Framing superseded | RH and Dirichlet GRH: Alpöge's Lean proof, certified 21 Nov 2026; the proof does not pass through Weil positivity (`docs/RH-PROOF-PARALLELS.md`) |
| 20 | GUE level repulsion (D5) | Open, not revisited | §13 [L1] |
| 21 | Hodge classes form a graded subring (H2) | Lean (in our setting) | `mul_mem_hodgeSubalgebra` (`S47/DeligneCircle.lean`) |
| 22 | Integral and Kähler versions false; "only k = 1 is proven" (H3) | Reframed | Lefschetz (1,1); Markman (2025) for abelian fourfolds; `docs/HODGE-STATUS.md` |
| 23 | Genus-2 zero set is a divisor; coupling preserves equilibria (A13, E3, B8) | Partly, in Lean | `apply_eq_zero_of_odd`, `apply_eq_zero_of_odd_of_diag_eq`, `fderiv_extend_coupling` (`S46/SplitReflection.lean`); `Fugue.equilibrium_preserved` |
| 24 | `HSLN.mul` left as `sorry` (composition Q5) | Lean | `Siegel/GradedRing.lean`: `coe_mul`, `instGCommRing` |
| 25 | Machine-learning and cryptographic probes (F, G) | Unchanged; outside the workshop's scope | — |

**Corrections that matter for current work:** rows 6, 8 and 14, and the reframings in rows 9 and
19. Details follow.

---

## 1. The geometric kernel (A)

- **`Θ_{E8} = E₄` (A1, A2).** Lean in `fugue-formal` (`Fugue.thetaE8_eq_E₄`; `Fugue.reprCount_e8`
  turns the June counts 240, 2160, 6720 into theorems). Classical: Hecke's theta series; the
  coefficients are Eisenstein's `240σ₃(n)`.
- **The zero set of `E₄` (A3, A6, A10).** `fugue-formal`'s map listed A6 as not formalised, because
  the valence formula was missing. It is now **Lean**: `E₄_eq_zero_iff` (`E₄ z = 0 ↔ ∃ γ, γ•ρ = z`)
  and `exists_E₄_zero_im_iff` (heights `(√3/2)/(c² − cd + d²)` with `c, d` coprime), in
  `Zeros/Eisenstein.lean`. With `|q| = e^{−2πy}` this is exactly the October formula
  `|q| = exp(−π√3/(c² − cd + d²))`. `exists_E₄_zero_im_eq_prime_iff`
  (`Zeros/EisensteinPrimes.lean`) says height `(√3/2)/p` occurs iff `p ≢ 2 (mod 3)`, i.e. iff `p`
  is a norm from `ℤ[ρ]`. The analogue for `E₆` at `i` is `E₆_eq_zero_iff`, `exists_E₆_zero_iff_exists_ideal`.
  Classical: the valence formula (see Serre, *Cours d'arithmétique*, VII).
- **`E₄` is a Hecke eigenform (A5).** `fugue-formal` gave "Mathlib has no Hecke operators" as the
  reason this was not formalised. It is now **Lean** for every level-one `E_k`, `k ≥ 3`:
  `heckeSeries_qExpansion_E`, from TauCeti's `heckeTLevelOne_E`. Classical (Hecke, 1937).
- **Sturm bound vs zero count (A8).** The June claim stays refuted. The correct tool, the weighted
  valence formula, is now in use in Lean (TauCeti `valence_formula_weighted`; our
  `S55/ValenceLine.lean`).
- **Normalisation.** The June line "η²⁴ = (2π)⁻¹²·Δ" uses the Weierstrass discriminant
  `g₂³ − 27g₃²`. With the normalisation `Δ = q∏(1 − qⁿ)²⁴` of ledger A4, Mathlib defines
  `discriminant z := (eta z) ^ 24` (`Mathlib/NumberTheory/ModularForms/Discriminant.lean`), so
  `η²⁴ = Δ`. This is a convention, not an error, but the two should not be mixed.

## 2. The two products (B, C)

- **C1–C9: Lean**, in `Formal/Fugue/TwoRings.lean` and the workshop's `CauchyDirichlet/`: the module
  structure (`dirichletAct_mul`, `dirichletAct_X`), Bell series as a ring map (`bell_mul`), and the
  derivations `D_ℓ` for additive `ℓ` (`ellDerivation_apply`, `logDerivation_zeta`,
  `vonMangoldt_eq_logDeriv_zeta`). The owner's terms since 28 Nov 2026 are *Cauchy algebra* and
  *Dirichlet algebra* in place of the June/October "Ring A/Ring B".
- **Ramanujan's identity mixing the products.** `E₄_mul_E₄_eq_E_eight` and `sigma_seven_eq`
  (`CauchyDirichlet/SigmaSeven.lean`), restating `fugue-formal`'s `Fugue.E₄sq_eq`. Classical
  (Ramanujan, 1916).
- **C12 (products of eigenforms).** The refutation stands (`Fugue.discriminant_mul_E₄_not_multiplicative_eigenvalue`).
  The October audit named the Rankin–Cohen bracket as the equivariant product. It is now in Lean:
  `rankinCohenOne_E₄_E₆` gives `[E₄, E₆]₁ = −3456Δ` (`SerreDerivative/RankinCohen.lean`), with a
  power-series version in `CauchyDirichlet/RankinCohenSeries.lean`. Classical (Rankin, 1956; Cohen, 1975).
- **Open (composition Q7).** A theorem saying the two products agree only on trivial data is not in
  Lean. `Fugue.cauchy_ne_dirichlet` and `not_ringEquiv_powerSeries` are the nearest results.

## 3. The multiplicative locus and Rankin–Selberg: a correction

The October text (composition §2.5; ledger C11) presents closure of multiplicative functions under
Dirichlet convolution `∗` as the reason for "the Rankin–Selberg product". It says composition
reduces locally to "multiply their Euler factors".

That holds for products of L-functions: `L(f, s)L(g, s)` has Dirichlet coefficients `f ∗ g`, and
its Bell series is the product of the two Bell series (`bell_mul`). **The Rankin–Selberg
convolution is a different operation.** Its coefficients are the pointwise product `aₙbₙ`. The
pointwise product of two multiplicative functions is multiplicative, but its Bell series is not the
product of the Bell series. At a good prime it is
`(1 − PQT²) / ∏_{i,j}(1 − xᵢuⱼT)`: degree 4 in the denominator, plus a numerator that becomes the
factor `L(2s − k₁ − k₂ + 2, χ₁χ₂)` after completion. In Lean:
- `satake_product` and `rankin_local` (`S69/LocalRankin.lean`): the generic local identity;
- `rankin_local_P` (`S69/ThetaCoeffs.lean`): its instance for `f₁ ⊗ f₂` at every `p ≥ 5`, with
  numerator `1 − χ₋₄(p)p³T²`;
- the Eisenstein instance, already in `fugue-formal`: `Fugue.LSeries_sigma_mul_sigma`,
  `Σ σ_a(n)σ_b(n)n^{−s} = ζ(s)ζ(s−a)ζ(s−b)ζ(s−a−b)/ζ(2s−a−b)` (Ramanujan, 1916).

So the June "Rankin–Selberg closure" belongs to the pointwise product, and the correction factor
in S69's identity `L(ψ, s) = (1 + 27·9^{−s}) L(2s − 3, χ₋₄) D(s)` is exactly the term that the
∗-closure reading leaves out. Classical: Rankin (1939), Selberg (1940); Shimura (1976) for the
version with nebentypus.

## 4. Eta quotients: Newman, Ligozat, and the nebentypus

**The June statement** (`math-connections.md` §1, repeated in composition §2.6 and ledger C14): an
eta quotient "is a modular form of weight k = ½·∑ r_d on Γ₀(N), provided" two congruences mod 24
hold and Ligozat's cusp orders are nonnegative.

**Correction.** Those conditions give a form of weight `k` on `Γ₁(N)` with **nebentypus**
`χ(d) = ((−1)^k ∏_δ δ^{r_δ} / d)` (a Kronecker symbol). The form lies on `Γ₀(N)` with trivial
character only when `(−1)^k ∏ δ^{r_δ}` is a square. The weight condition `Σ r_δ = 2k` must also be
imposed. This is the theorem of Newman (1957, 1959) and Gordon–Hughes (1993), with orders at cusps
by Ligozat (1975); see Ono, *The Web of Modularity* (2004), Theorems 1.64–1.65. In Lean it is
TauCeti's `etaQuotientModularForm_mem_modFormCharSpace` and
`etaQuotientCuspForm_mem_cuspFormCharSpace` (`DedekindEta/Nebentypus.lean`, docstring: "Ono,
Theorem 1.64"). Our `scripts/numerics/eta_span.py` (S51) already states the corrected form. The
June Ligozat formula matches TauCeti's `etaQuotientOrder` up to the positive factor
`N/(gcd(c, N/c)·c)`, so the sign conditions agree.

**Why it matters now.** Both S69 forms have nontrivial nebentypus, so the June statement would
have mislabelled them:
- `f₂ = η(2z)³η(6z)³ ∈ S₃(Γ₁(12))` with character `χ₋₃` (`eta26Form`,
  `eta26Form_mem_cuspFormCharSpace`, `eta26Char_eq`). Here `(−1)³·2³6³ = −3·12²`.
- `f₁`'s four blocks `F_i = E(dz)θ(d′z)` are eta quotients of level 144 with character
  `(3/d) = χ₁₂(d)` (`charF_eq`, `eBlock`, `thBlock`, `f1Form_mem_cuspFormCharSpace`).

**What survives of "admissibility is linear".** The admissible exponent vectors (any character)
form an additive monoid. The map `r ↦ χ_r` is multiplicative in `r`, because the Kronecker symbol is
multiplicative in its numerator and `(−1)^k` is multiplicative in `k`. So the admissible set is
graded by the character, and the trivial-character part is a submonoid. The additivity of
`etaQuotientChar` in `r` is not stated in Lean (§13 [L5]); it is a short lemma.

**"Eta quotients lose generic Hecke eigenforms": reframed.** It is true that an eta quotient has no
zeros in `ℍ` (`Fugue.etaQuotient_ne_zero`). But several eigenforms of our corpus are eta quotients
or short combinations of them:
- `η(2z)³η(6z)³` is a Hecke eigenform (`coeffB_prime_pow`, `coeffB_eq_eta26`);
- `η(4z)²η(8z)²` and `η(3z)²η(9z)²` are the CM newforms of `y² = x³ − x` and `y² + y = x³`
  (`modularity_curve32`, `modularity_curve27`);
- `f₁ = g + √−2·h` is a linear combination of four eta quotients (`qExpansion_f1Form_coeff`).

Classical: Martin (1996) classified the multiplicative eta quotients; Rouse–Webb (2015) studied
when eta quotients span spaces of modular forms. This also answers October composition Q3 in part:
the ℂ-span of admissible eta quotients of fixed level is closed under products, since exponents
add. It contains forms with interior zeros, such as linear combinations like `f₁`, and its
admissibility is checked term by term.

## 5. Characters and twists: ℤ[i], ℤ[ω], ℚ(ζ₁₂)

**June material.** `ζ∗χ₋₄ = r₂/4` and `6(ζ∗χ₋₃) = r_hex` (C6, C7, D8); `ζ·L(χ_D) = ζ_K`; fig 39's
"Replace ζ's all-ones coefficients by a Dirichlet character χ … applies unchanged";
`aSeq_compose_isMult` ("twist by any multiplicative function stays in the locus").

**Now in Lean.**
- Jacobi's two-square count and the hexagonal count: `Fugue.card_sq_add_sq` and
  `Fugue.card_hexagonal`, re-derived from ideal counts in `card_sq_add_sq` and
  `card_sq_sub_mul_add_sq` (`Zeros/TwoSquares.lean`, `Zeros/EisensteinLattice.lean`). Classical
  (Jacobi, 1829/1834).
- Dedekind zeta functions as products of `L(χ)`: `dedekindZeta_gaussian`, `dedekindZeta_eisenstein`
  (`Zeros/IdealCount.lean`), and for `ℚ(ζ₁₂)`, `dedekindZeta_twelve`,
  `dedekindZeta_twelve_eq_gaussian_mul`, `dedekindZeta_twelve_eq_eisenstein_mul`
  (`Dedekind/Twelve.lean`). Classical (Dedekind; abelian case of the class-field factorisation).
- Hecke characters of `ℤ[i]` and `ℤ[ω]` as eta quotients: `modularity_curve32` (`a_p(y² = x³ − x) =
  c_p(η(4z)²η(8z)²)`) and `modularity_curve27`. Classical: Deuring (1953) for CM curves, and Hecke
  for the theta series.

**Reframed: twisting is not "unchanged".** For Dirichlet characters, a twist is a ring endomorphism
of the Dirichlet algebra that commutes with every `D_ℓ`. To that extent fig 39 holds. For forms and
Hecke characters, a twist changes the level, the nebentypus, the root number and the centre:
- `ψ = Φ₁∘N_{K/ℚ(i)} · Φ₂∘N_{K/ℚ(ρ)}` (`psi_split`, `S69/HeckeSplit.lean`), with
  `Φ₁(α) = ω₁(α)ᾱ` (`ω₁` of order 8 on `𝔽₉^×`) and `Φ₂(β) = ω₂(β)β²`.
- The two theta series land in different spaces: `f₁ ∈ S₂(Γ₀(144), χ₁₂)` and
  `f₂ ∈ S₃(Γ₀(12), χ₋₃)`. The product of the nebentypes, `χ₋₄ = χ₁₂χ₋₃`, is the character in the
  Rankin–Selberg correction factor.
- **The level of `f₁` is 144, not 288** as S69 first wrote. Corrected 1 Dec 2026 by PARI and by
  `f1Form_mem_cuspFormCharSpace` with `qExpansion_f1Form_coeff` (every `n`, not only to a Sturm
  bound). This correction is in current work, not in June.
- The centre of `L(P, s)` is `s = 2`, since `Λ(4 − s) = −Λ(s)` with
  `Λ(s) = 20736^{s/2}Γ_ℂ(s)Γ_ℂ(s − 1)L(ψ, s)`. It is not June's `½` or the BSD `1`.

## 6. `L(P, s)`, its functional equation and its sign

`P` is not a June object. The June ingredient is the parity lemma
`central_vanishing_of_rootSign_neg` (`HSLNLFunctions.lean`, sorry-free in June): `w = −1` forces a
zero at the centre. Current status:
- **The sign.** `W = −1` by Tate's local formula, in Lean: `tateW_eq` (`Zeta12/TateGlobal.lean`),
  with the local Gauss sums in `Zeta12/RootNumberLocal.lean`. PARI `lfuncheckfeq` agrees with
  `W = −1` to `10⁻¹³⁵` and fails with `W = +1` (printed only).
- **The functional equation `Λ(4 − s) = −Λ(s)` is not in Lean** (§13 [L2]). Hecke's theorem
  (1918, 1920) gives it classically. S69 stages 2–6 build it by Rankin–Selberg.
- **Consequence for the forced-zero counts.** `forcedZeros_three`, `forcedZeros_five` and
  `forcedTotal_eq` (`Zeta12/ForcedZeros.lean`, `ForcedTotal.lean`) count pieces with root number
  `−1`. They are central zeros only given the FE of each piece. Today those FEs are Hecke's theorem
  plus numerics (`zeta12_forced_zeros.py --signs`), not Lean.
- **Progress on the route.** Both factors are cusp forms in Lean with Hecke's two-form FE
  (`functional_equation_f1` at level 144, `functional_equation_eta26` at 12). The local identity
  holds at every `p ≥ 5` (`rankin_local_P`). The factor `1 + 27·9^{−s}` at 3 and the global identity
  are checked exactly for `p < 200` to order `T⁶` by `zeta12_rankin_selberg_p.py` (script only).
  Stage 2's inversion identity is asserted exactly in `ℤ[ζ₁₄₄]` by `s69_stage2_theta.py` (commit
  `8124848`) and is not yet in Lean.

## 7. Ramanujan's `τ` and 691

The June material (appendix A §2; fig 41; ledger C16b's "twin of `τ ≡ σ₁₁ (mod 691)`") is now Lean
throughout:
- `RamanujanTau.exists_tau`: integer `τ`, multiplicative, the prime-power recursion, the full Hecke
  relation, and `τ(n) ≡ σ₁₁(n) (mod 691)` (`ramanujanTau_congr`). The later triage note that
  multiplicativity "needs Hecke operators" is superseded. Classical: Ramanujan (1916), Mordell (1917).
- Two further derivations of 691: from the Leech lattice, `leech_shell_mul_691` and
  `ramanujanTau_modEq_of_leech` (`S47/LatticeCongruence.lean`); and through class numbers,
  `classNumber_sum_mod_691` (`Hub/TauFromCurves.lean`, via the Eichler–Selberg trace formula in
  Popa–Zagier's proof). The Hecke polynomial mod 691 is `heckePoly_tau_mod_691`.
- The `τ`-homomorphism of appendix A §2 is `τ(mn) = τ(m)τ(n)` for coprime `m, n`. Its June
  "inversion" stays refuted (H13).
- Open: Deligne's bound `|τ(p)| ≤ 2p^{11/2}` (not in our Lean; Deligne, 1974).

## 8. BSD (D16–D18; number-theory Q1–Q3)

- **Algebraic ranks.** All in Lean with no inputs: 11a1 rank 0 with five rational points
  (`finrank_point_curve11a2`, `card_point_curve11a2`; Cremona/LMFDB labels per
  `docs/S52-PACKAGE.md`); 37a1 rank 1 (`finrank_point_curve37a1`); 389a1 rank 2
  (`finrank_point_curve389a1`); 5077a1 rank 3 (`finrank_point_curve5077a1`). The June figure's
  rank pattern is now partly theorem: the algebraic side is proved, and the analytic side is below.
  The curve 14a1 was not revisited.
- **Q1, a certified proof of analytic rank ≥ 2 for 389a1.** Answered, given one named input, by
  modular symbols rather than the smoothed sum `S`. `cuspIntegral_eq_zero_level389` follows from the
  kernel-checked certificate `cert389_ok`, and `two_le_analyticOrder_389a1` holds under the
  structure `Modularity389` (`S52/Analytic389.lean`). Classical: Manin (1972). Removing the input
  means proving modularity of 389a1; that is open for us.
- **Q3, a cheap certificate for parity.** At prime level and weight 2, `w = −a_N` (Atkin–Lehner,
  1970). S51 stage 11 and `S52/Analytic389.lean` use this (`a₃₈₉ = 1`).
- **C16, `η²(z)η²(11z)` and 11a1.** The newform is in Lean (`LevelEleven.exists_newform`), as are
  its FE and `L(f, 1) > 0` (`ElevenFunctionalEquation`). The curve–form link holds only mod 5
  (`modularity_mod_five`, `S55/TorsionCongruence.lean`). Full modularity of 11a1 enters as the named
  input `BSDInputs11Three`. Classical: Eichler (1954), Shimura. For the CM curves 27a3 and 32a,
  modularity is proved in Lean (§5).

## 9. RH-adjacent (D2–D5, H7, H8)

- **D3 / C14, "symmetry is not enough".** Strengthened by a workshop computation. In S42 an Epstein
  zeta function `Z = A + B` (two Euler products with the same FE) has a zero off the line at
  `0.93297 + 15.66825i`, certified by interval arithmetic (`epstein_certified_zero.py`,
  `epstein_offline_zeros.py`; `docs/S42-PROGRESS.md`). Classical: Davenport–Heilbronn (1936).
- **H7, H8 and `HSLNZeta`'s "we do not prove it -- nobody has".** Dated. RH and GRH for Dirichlet
  L-functions have a Lean proof by Alpöge, certified by the Lean FRO and the Mathlib Initiative on
  21 Nov 2026. No human-readable account exists yet. According to Rubinstein's account
  (`docs/RH-PROOF-PARALLELS.md`), the proof uses neither Weil positivity nor a Hilbert–Pólya
  operator. Weil's criterion stays an equivalent form, so positivity for `ζ` now follows; it is no
  longer "the single open node". GRH for Hecke characters of `K = ℚ(ζ₁₂)` and for GL₂ forms
  (`f₁`, `f₂`, `L(P, s)`) remains a hypothesis.
- **D5 (GUE).** Open and not revisited (§13 [L1]).
- **D4 (explicit formula).** As in `fugue-formal` (`QuasiRH/*`, `FormalPNT`), unchanged.

## 10. Hodge and Tate (H2–H5)

- **H2 `hodge_mul`.** Lean in the workshop setting: `mul_mem_hodgeSubalgebra`
  (`S47/DeligneCircle.lean`). Hodge classes, defined as the fixed points of the Deligne circle, form
  a subalgebra of the exterior algebra.
- **H3.** The June caveats (integral version false: Atiyah–Hirzebruch, 1962; Kähler version false:
  Voisin, 2002) stand. The October gloss "only k = 1 is proven" is right for general varieties
  (Lefschetz (1,1), hence dimension ≤ 3). For our test-beds more is known: all abelian fourfolds
  (Markman, 2025), and Fermat varieties in the ranges of Shioda and Kang.
  `docs/HODGE-STATUS.md` §2 places every test-bed in a proved region, and the S43–S52 computations
  reproduce the known answers. One unrefereed claim is recorded there: Engel–de Gaay
  Fortman–Schreieder, that the integral conjecture fails for one-cycles on a very general ppav of
  dimension ≥ 4.
- **Tate.** There are no Tate claims in June. The workshop's Tate shape for `H²(E_i × E_i)` (S62
  `TatePole`, `GaloisTate`) is new material, not a re-check.
- **H4, H5** (the E8 torsion remark; "cup product splices strands"): the refutations stand. The
  algebraic classes in our Lean statements are inputs, not outputs of a cycle class map
  (`HODGE-STATUS.md` §1).

## 11. Genus 2: divisors and coupling (A13, E2–E5, B8)

- **A13.** The October correction (the zero set is a divisor, not a curve) has a Lean instance.
  `apply_eq_zero_of_odd`: in genus 2, every form of odd weight vanishes on the product locus
  `Z₁₂ = 0`. `apply_eq_zero_of_odd_of_diag_eq`: it also vanishes on `Z₁₁ = Z₂₂`
  (`S46/SplitReflection.lean`). These are the Humbert surfaces `H₁`, `H₄` in the divisor of Igusa's
  `χ₃₅`; the identification of the divisor is from memory, as the file says.
- **E3 / B8** ("gravity keeps the destination"; the direct sum decouples). `fderiv_extend_coupling`
  says that for `k|m|` even, the derivative of `F` vanishes in every coupling direction along the
  product locus. So the decoupled locus is invariant under any `Sp`-invariant gradient flow built
  from `F`. Passing to `det(Im Z)^k|F|²` is marked `[hand]` in the file. With
  `Fugue.equilibrium_preserved` and `couplingMatrix_posSemidef_iff`, this is the precise form of
  the June dynamics claims.
- **Composition Q5.** `HSLN.mul` was a `sorry`; Siegel forms of every degree now form a graded ring
  (`Siegel/GradedRing.lean`, `coe_mul`, `instGCommRing`).

## 12. Unchanged

Training and dynamics (F1–F9), cryptographic probes (G5–G11), the factoring family (D9–D15,
H12–H16) and the meta-observations (I, J) are outside the workshop's work since October. Their
grades in `evidence-ledger.md` stand. The `fugue-formal` theorems covering D12, D13, H12 and H16
(`Fugue.detector_iff`, `first_spike_is_minFac`, `totient_reveals_factors`, `pos_injective_odd`) are
unchanged.

## 13. Absence listings (run 1 Dec 2026, in `~/Math/formal-workshop/tau-track`)

- **[L1] GUE / pair correlation:**
  `rg -n -i '\bGUE\b|wigner|montgomery' ../scripts TauTrack -g '*.py' -g '*.lean'`
  → no hits.
- **[L2] FE of `L(P, s)` or of a Hecke L-function over `K`:**
  `rg -n -i 'functional_equation|one_sub|FE' TauTrack/Zeta12 TauTrack/S69 -g '*.lean' | rg -i theorem`
  → only `functional_equation_eta26` and `functional_equation_f1` (the two factors), plus
  unrelated names. Also
  `rg -n -i 'functional|one_sub' .lake/packages/TauCeti/TauCeti/NumberTheory/LFunctions/Grossencharacter`
  → docstring mentions only, no theorem. At the pin, TauCeti has `Grossencharacter.heckeTheta`
  (Neukirch VII §7), `GaussSum`, `Conductor`, `Inverse` and `Harmonic`, but no FE.
- **[L3] 11.4.a.a congruence mod 61:**
  `rg -n -i '11\.4\.a|newform114|level ?11.*weight ?4|weight ?4.*level ?11' TauTrack -g '*.lean'`
  → no hits. `rg -n '\[ZMOD 61\]|ZMod 61' TauTrack -g '*.lean'` → only `Zeta12/JacobiHecke.lean`
  (`ind61`, `orderOf_61`), which is unrelated.
- **[L4] A two-products-coincide-only-trivially theorem (Q7):**
  `rg -n 'theorem [a-zA-Z_]*(cauchy|Cauchy)[a-zA-Z_]*(dirichlet|Dirichlet)|…' ~/Math/Formal/Fugue TauTrack`
  → only `cauchy_ne_dirichlet` and `not_ringEquiv_powerSeries`.
- **[L5] Multiplicativity of the eta-quotient character in `r`:**
  `rg -n 'etaQuotientChar' .lake/packages/TauCeti/TauCeti TauTrack -g '*.lean' | rg -i 'add|mul'`
  → docstring lines only; no lemma.
- **[L6] Deligne's bound for `τ`:** `rg -n -i 'deligne' TauTrack -g '*.lean' | rg -i 'bound|theorem'`
  → no bound for `τ` (hits are Deligne's circle, fixed part and Hasse invariant).

## 14. Five next actions

*Update, 1 Dec 2026 (later): action 1 is done, `S69/TwistTheta.lean` (commits 9134c86, 39787d8, cfb69f4). It reuses `Zeros/EisensteinTheta` and `gaussSum_chiFour`, not S42's `psiTheta_inv`.*

1. **S69 stage 2 in Lean.** Prove the inversion asserted by `s69_stage2_theta.py`, `Θ_φ(t) =
   N^{−3}t^{−2}Θ_{φ′}(1/(tN²))` with the symplectic finite Fourier transform, for
   `φ = [144 | c]χ₋₄(d)`. Templates already in the corpus: `Zeros/EisensteinTheta.lean`
   (two-variable Poisson), S42 `psiTheta_inv` / `psiFE_feq` (`S42/GaussPsiL.lean`: a theta series
   with a harmonic polynomial and a character, already inverted), and `gaussSum_chiFour = 2i`
   (`Zeros/CatalanDerivative.lean`), which is the Gauss sum the script's `φ′` carries.
2. **Inventory TauCeti's `Grossencharacter` at the pin before stage 3.** `heckeTheta`,
   `harmonicFactor`, `GaussSum`, `Conductor` and `inverse` exist; only the FE is missing ([L2]).
   Use the octo skill, then grep the exact names. Decide whether the parallel Hecke route needs the
   pin bump (the owner's decision) or only a Poisson step on `heckeTheta`, which would also check
   stage 6's sign independently.
3. **Close the sign loop with the June parity lemma.** Once stage 5 gives `Λ(4 − s) = WΛ(s)`,
   stage 6 shows `W = tateW = −1` and then `Λ(P, 2) = 0` in one line, the June
   `central_vanishing_of_rootSign_neg` argument. That would be the first central zero of `L(P, s)`
   in Lean. Meanwhile, state in `docs/S68-BEILINSON-BLOCH.md` that the `forcedZeros` counts assume
   Hecke's FE.
4. **Two dictionary corrections from June, with one small lemma.** (a) Add to `docs/DICTIONARY.md`
   the Rankin–Selberg correction of §3 (pointwise product, degree-4 local factor, correction factor;
   `rankin_local`, `Fugue.LSeries_sigma_mul_sigma`). (b) Add the nebentypus correction of §4, and
   prove `etaQuotientChar (r + s) = etaQuotientChar r * etaQuotientChar s` (weights adding) ([L5]).
   It is easy and worth doing now, since stage 3 will build more eta-quotient and character
   products at level 144.
5. **Stage 4 groundwork.** Before extending `RankinSelberg/CosetSum.lean` and `Unfolding.lean` from
   `Γ∞\PSL₂(ℤ)` to `Γ∞\Γ₀(144)` with nebentypus, search TauCeti and Mathlib (octo, then grep) for
   coset representatives of `Γ₀(N)`, Petersson products at level `N` and Eisenstein series with
   character. `Siegel/HeckeCosets.lean`, `RankinSelberg/Trace.lean` and
   `RankinSelberg/Level11.lean` are the in-corpus starting points.
