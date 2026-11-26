# S51 progress: two rank ladders (points and cycles), with the eta quotient at every prime level

Brief: `docs/RALPH-S51.md`. Plan: `docs/S51-PLAN.md`. Launched 26 Nov 2026 on the owner's word ("So with BSD we'd be
looking at pushing to a higher rank … For Hodge, I believe the goal is the same … Include the Eta Quotient too …
making sure not to leave any implications un-pursued"; "Launch it, let's do it").

**Grading tags.** `[Lean]` proved in Lean, no `sorry`; `[script]` asserted by a script that has been run;
`[source, P]` the paper's own text was read, `[source, S]` a later source states it; `[memory]` not yet checked;
`[hand]` computed by hand here, to be asserted; `[speculation]` a lead, claims nothing. No statement here claims
novelty, or progress on the Hodge conjecture or BSD. Unrefereed claims are cited as "claimed".

**Key facts carried forward.**
- **Two columns of one diagram.** Points are extensions (`Ext¹`), cycles are Hodge classes (`Hom`); BSD counts the
  first by a zero at the centre, Tate counts the second by a pole at the edge.
- **The ladders.** BSD: 11a1, 37a1, 389a1, 5077a1 (ranks 0–3, prime conductors). Tate and Hodge: `ρ = 2, 3, 4` on
  products of elliptic curves, codimension 2 on `Eⁿ`, Weil classes.
- **The eta quotient** `(η(z)/η(pz))^{r_p}`, `r_p = 24/gcd(12, p − 1)`: divisor `cuspidalIndex p·((0) − (∞))`,
  log-derivative `(πi·r_p/12)(E₂(z) − p·E₂(pz))`.
- **Provenance** (plan §2): June gave `L`-values and analytic ranks; the Fugue audit gave the leading coefficients;
  the `Ω·R` side is new.
- **No circular inputs**: at rank `≥ 1`, no leading-term theorem takes the regulator as an input.

## Stage table

| Stage | Content | Status | Commit |
|---|---|---|---|
| 0(a) | Library scan (Mathlib and TauCeti at the pin, TauCeti `main` and AxiomMath by code search); this file | done 26 Nov 2026 | see git log |
| 0(b) | Sources graded in `docs/S51-SOURCES.md` (§1 TauCeti's Lean statements; §2 the BSD ladder; §3 Tate and Hodge; §4 special cycles, eta, M₂₄; §5 the regrading). **Every `[memory]` of the plan regraded**, and the plan corrected: Tate counts classes over the base field; the eta criterion is Newman's and Gordon–Hughes's; Ogg 1973; Rouse–Webb answers E5 (only `S₂(Γ₀(11))` on the ladder is spanned by eta quotients); Gross–Kudla's setting; Yuan–Zhang–Zhang's status; the rank-2 wall reworded; Kolyvagin's three ingredients; "exactly 3" at 5077 is numerical. What stays `[memory]` is listed in §5 | done 26 Nov 2026 | see git log |
| 0(c) | `docs/S51-INPUTS.md`: **ten named inputs** of S42–S48 (S41 has none), three checks each. Findings: **F2**, the input `maninConstant` (`Ω = 5·L(f, 1)`) is the leading-coefficient half of BSD for 11a1 restated, not Manin's statement (fix in stage 4, from S36's `Λ_f`); **F1**, `PoincareFormula` is not tied to the Jacobian locus (stage 15); F3 (rank is the order half, acceptable, stage 4); F4 (S43's `Alg` is abstract; wording); three missing witnesses (stage 15). Correction recorded in `docs/S48-PACKAGE.md` §10 | done 26 Nov 2026 | see git log |
| 1 | E1: `logDeriv (η(z)/η(Nz)) = (πi/12)(E₂(z) − N·E₂(Nz))` for every `N ≥ 1` `[Lean]`; `θ log (η(z)/η(Nz))^{r_N} = −n_N − r_N·Σσ*_N(n)qⁿ` with `r_N = 24/gcd(N − 1, 12)` and `n_N` TauCeti's `cuspidalIndex N` `[Lean]`; at 11, `logDeriv u = πi·correctedE2 11` and `eta_arrow_eleven` (`TauTrack/S51/EtaLogDeriv.lean`) | done 26 Nov 2026 | see git log |
| 2 | R0: heights to 25 digits, root numbers, `Ω`, saturation | | |
| 3 | T0: Rankin–Selberg means; `ρ` by Frobenius | | |
| 4 | R1: rank 0 for 11a1 by 2-descent, or CS-R1 (see the scan: the template does not apply as it stands). **Also F2** (`docs/S51-INPUTS.md`): restate `BSDInputs11.maninConstant` as Manin's statement about `Λ_f`, and prove `Ω = 5·L(f, 1)` from S36 | | |
| 5 | T1: `ρ(E × E′) = 2 + rank Hom(E, E′)`, over `ℤ`, from S43's `integralHodgeConjectureFor_EiEi` | | |
| 6 | E2, E3: `Δ(z)/Δ(Nz)` and `(η(z)/η(pz))^{r_p}` on `Γ₀`, from TauCeti's eta-quotient criterion | | |
| 7 | E4: the Eisenstein split of `S₂(Γ₀(p))`; exact `L(E, 1)/Ω` by modular symbols | | |
| 8 | R2: `r ≤ rank` for 37a1, 389a1, 5077a1 | | |
| 9 | R3: exact ranks, or a construction sheet | | |
| 10 | T2: codimension 2 on `Eⁿ` | | |
| 11 | R4: `w = −1 ⇒ L(f, 1) = 0` at every level, from TauCeti's Fricke functional equation; the analytic half for 37a1 | | |
| 12 | R5: rank two by special cycles, CS-R2 | | |
| 13 | T3, T4: the seed `P₀`; Schoen, the sixfold; exterior powers (CS5) | | |
| 14 | E5: eta quotients spanning cusp forms; the bridge to S50 (record only) | | |
| 15 | D4: cold review; `docs/S51-INPUTS.md` completed | | |
| 16 | The package: `docs/S51-PACKAGE.md`, HODGE-STATUS, DICTIONARY §12, ROADMAP row S51 | | |

## The queue (plan §6; one result at a time)

| # | Result | Track | Target | Stage | Status |
|---|---|---|---|---|---|
| 1 | `logDeriv (η(z)/η(Nz))` for every `N`; `logDeriv u = πi·Ẽ₂` at 11 | E1 | `[Lean]` | 1 | done |
| 2 | The ladder, convergent: heights to 25 digits, roots, saturation | R0 | `[script]` | 2 | |
| 3 | Poles count cycles: Rankin–Selberg means; `ρ` by Frobenius | T0 | `[script]` | 3 | |
| 4 | Rank 0 for 11a1 by 2-descent; BSD for 11a1 from three inputs | R1 | `[Lean]` | 4 | |
| 5 | `ρ(E × E′) = 2 + rank Hom`; the ladder `ρ = 2, 3, 4` | T1 | `[Lean]` | 5 | |
| 6 | `Δ(z)/Δ(Nz)` on `Γ₀(N)`; the roots at 23, 37 | E2, E3 | `[Lean]` | 6 | |
| 7 | The split of `S₂(Γ₀(p))`; exact `L(E, 1)/Ω` by modular symbols | E4 | `[script]` | 7 | |
| 8 | `r ≤ rank` for 37a1, 389a1, 5077a1 | R2 | `[Lean]` | 8 | |
| 9 | Exact ranks by 2-descent | R3 | `[Lean]` | 9 | |
| 10 | Codimension 2 on `Eⁿ` | T2 | `[script]`, `[Lean]` | 10 | |
| 11 | The functional equation at level `N`; the analytic half for 37a1 | R4 | `[Lean]` | 11 | |
| 12 | Rank two by special cycles | R5 | `[script]`, CS-R2 | 12 | |
| 13 | Beyond products of divisors; the seed `P₀` | T3 | `[Lean]`, CS | 13 | |
| 14 | Exterior powers of Hodge structures | T4 | `[Lean]` or CS5 | 13 | |
| 15 | Eta quotients spanning cusp forms | E5 | `[source]`, `[script]` | 14 | |

## Components (filled as they are proved)

- **`dlog` of the eta quotient** (stage 1, `[Lean]`): `logDeriv_eta_div_eta_mul`, `logDeriv_eta_div_eta_mul_pow`
  (every `N ≥ 1`, every power `r`); `etaRootExponent` (`r_N`), with `etaRootExponent_mul`
  (`r_N·(N − 1) = 24·cuspidalIndex N`), `even_etaRootExponent`, `etaRootExponent_eq_two_mul_den`; the expansion
  `etaRootExponent_div_mul_coeff_zero`, `div_mul_coeff_correctedE2`; at 11, `etaQuot11_eq`, `logDeriv_etaQuot11`,
  `eta_arrow_eleven`. For stage 6 (the divisor at every prime) and stage 7 (the Eisenstein split).

## Open problems

None yet beyond the walls of plan §5.

## Construction sheets

### CS-R1, opened in stage 0(a): 2-descent for 11a1 against TauCeti's template

- **Objects.** `W : Y² = f(X) = X³ − 4X² − 160X − 1264`, the model of 11a1 with `X = 4x`, `Y = 4(2y + 1)`
  `[hand]`; its étale algebra `A = ℚ[X]/(f)`; the descent map `μ : W(ℚ) → A^×/(A^×)²`, `P ↦ x(P) − T`
  (TauCeti `MordellWeil/XSubT.lean`); the Selmer group `Sel₂ ⊂ A^×/(A^×)²` cut out by the local images.
- **How they interact.** `E(ℚ)/2E(ℚ) ↪ Sel₂`; `2^rank·#E(ℚ)[2] ≤ #Sel₂` (`pow_rank_le_card_selmerGroup₂`). For 11a1
  `E(ℚ)[2] = 0` (the torsion is `ℤ/5`), so `rank = 0` iff `Sel₂ = 1` when `Ш[2] = 0`.
- **What cannot work as it stands.** The global bound `pow_rank_add_one_le_prod` assumes `v(disc f) ≤ 1` at
  every prime. Here `disc f = 2⁸·(−11⁵)` (checked by computer, stage 0(a)). No integral model of 11a1 has
  `11⁵ ∤ disc f`, because the minimal discriminant is `−11⁵`. And a model `y² = f(x)` always has bad reduction at 2,
  so for a curve with good reduction at 2 it has `v₂(Δ) ≥ 12` and `2⁸ | disc f` (`Δ = 16·disc f`) `[hand]`. The same
  obstruction at 2 holds for 37a1, 389a1 and 5077a1: `disc f = 2⁸·37`, `2⁸·389`, `2⁸·5077` for the models
  `X³ − 16X + 16`, `X³ + 4X² − 32X + 16` and `X³ − 112X + 400`.
- **What works nearby.** `two_mul_card_selmerGroup₂_le_card_selmerGroupA` with `S = {2, 11}`:
  `2·#Sel₂ ≤ #A(S, 2)`, the `S`-unramified square classes. That group is too large to give rank 0 alone.
- **What is missing.** The local images `μ(W(ℚ₂))` and `μ(W(ℚ₁₁))` (sizes `2·#W(ℚ₂)[2]` and `#W(ℚ₁₁)[2]`,
  `[source, P]`: Schaefer–Stoll 2004, Lemma 4.4 and §5; at the real place `#W(ℝ)[2]/2`, `[hand]` from Cremona §3.6), and the cubic field `ℚ[X]/(f)` (its discriminant, class group, units),
  in TauCeti's `LocalCondition.lean` language. TauCeti defines the local condition and base change, and proves
  unramifiedness where `v(disc f) ≤ 1` (`SquarefreeDiscriminant.lean`); it does not compute images at other
  primes.
- **What to read.** TauCeti `MordellWeil/LocalCondition.lean`, `SelmerGroupA.lean`, `SemilocalComparison.lean`;
  Cremona, *Algorithms*, §3.6; Schaefer–Stoll, "How to do a `p`-descent on an elliptic curve". A classical
  proof of rank 0 for 11a1 was not located in the textbooks tried; Billing–Mahler 1940 treat 11a3 (`[source, S]`),
  and Mazur 1977 gives `J₀(11)(ℚ) = ℤ/5` (`[source, S]`): `docs/S51-SOURCES.md` §2.
- **Decision for stage 4.** Compute the cubic field and the two local images by script first. Then decide between
  the local-image route in Lean and a recorded sheet.

### CS-E, from the plan: the eta multiplier at prime level

Largely closed by the scan: TauCeti has the multiplier (`etaMultiplier`, Dedekind-sum and Kronecker forms) and the
eta-quotient criterion of Ligozat type (`etaQuotient_slash_eq_smul`, `etaQuotientChar`, `etaQuotientModularForm`)
with orders at the cusps (`etaQuotientOrder`, Ligozat's formula). Stage 6 applies them.

### CS-L37, from the plan: the newform of level 37 in Lean

Open; to be filled in stage 11.

### CS-R2, from the plan: rank two

Open; to be filled in stage 12. From stage 0(b) (`docs/S51-SOURCES.md` §§4–5), to start from:
- The Gross–Kudla cycle with three equal forms of prime level has sign `a_N(f)`, the root number: the cycle case is
  37 and 5077, not 389, and there the conjectured height is 0 because `L(f, s − 1)²` divides the triple product
  `[hand]`. So "the diagonal cycle on `X₀(389)³`" is not the object for rank 2.
- The objects that are proposed for rank 2 over `ℚ`: generalised Kato classes (Darmon–Rotger; `p`-adic, one form
  of weight 2 and two of weight 1, `[memory]` for the weights; conjectural), and over function fields the Heegner–Drinfeld cycles of Yun–Zhang
  (a theorem, for even `r`).
- The trace of the Heegner points is torsion at 389 for every `K` (`[hand]` from Gross–Zagier).

Carried from S48 (text in `docs/S48-PROGRESS.md` and `docs/S48-PACKAGE.md` §8): CS1 (Schoen), CS2 (the sixfold),
CS3 (rank two, now CS-R2), CS4 (weight 3/2), CS5 (exterior powers of Hodge structures; stage 0(a) confirms that
TauCeti's `Geometry/Hodge/` has duals, products and internal Hom, but no exterior or tensor powers).

## Leads

None yet.

## Implications ledger

Every result's implications, each with a status: pursued (where), a later stage, a construction sheet, or out of
scope (with the reason). No row stays blank.

| From | Implication | Status | Where |
|---|---|---|---|
| S48 `SemiregularTransport` fix | the seed `P₀ = X × X̂` must be a member of S47's family | later stage | 13 |
| S48 `BSDInputs11` | rank 0 is provable by descent; `Ш[2]` from the same Selmer group | construction sheet, then stage | CS-R1, 4 |
| S48 Eisenstein congruence mod 5 | the eta quotient's log-derivative is the Eisenstein series | pursued (`eta_arrow_eleven`) | stage 1 |
| S48 cusp class of order 11 at 23 | the root `(η(z)/η(pz))^{r_p}` at every prime, divisor `cuspidalIndex p` | later stage | 6 |
| Probe: index 2 at 5077a1 | saturation must be checked at every rung | later stage | 2 |
| Probe: genuine zeros at 389, 5077 | exact vanishing by modular symbols at 389 | later stage | 7 |
| `τ ≡ a_n (mod 11)` (M₂₄ twining) | eta products of cycle shapes at other levels | later stage, record only | 14, S50 |
| S41, S48 stage 10 | poles count cycles at every rung of T | later stage | 3 |
| June scan (fork, 26 Nov 2026) | June carried only `L`-values from point counts and `η(z)²η(11z)²`; S48's machinery is new | later stage (provenance in the package) | 16 |
| S43 `integralHodgeConjectureFor_EiEi` | the integral statement at every rung of T, not only over `ℚ` | later stage | 5 |
| Proposal: rank 0 from `L(E, 1) ≠ 0` and Kolyvagin | out of scope: it hides modularity and the Heegner-point inputs behind one citation, for no gain over 2-descent | out of scope (reason given) | — |
| Proposal: prove `η(z)²η(11z)²` is the newform | already done (`LevelEleven.exists_newform`) | done earlier | — |
| Scan: TauCeti's eta-quotient criterion | S48's hand proof of `etaQuot11_smul` is an instance; the invariance at every prime level is a corollary | later stage | 6 |
| Scan: TauCeti's Fricke functional equation at level `N` | `w = −1 ⇒ L(f, 1) = 0` is a corollary at every level; S36's `ElevenFunctionalEquation` is an instance | later stage | 11 |
| Scan: the descent bound needs `v(disc f) ≤ 1` | it fails at 11 for 11a1, and at 2 for every curve with good reduction at 2 (all four rungs); local images at bad primes are needed | construction sheet | CS-R1, 4, 9 |
| Scan: no Néron–Severi group or Picard number in any library | T0–T2 rest on our own classes (S43, S47 `endoGraph`, S48 stage 10) | later stage | 3, 5 |
| 0(c) F2: `maninConstant` is the leading half of the conclusion | restate as Manin's statement on `Λ_f`; prove `Ω = 5·L(f, 1)` from S36; the S48 account of "four inputs" is corrected | later stage | 4 |
| 0(c) F3: `rank` is the order half | acceptable for an input about `E(ℚ)`; removed if the descent goes through | later stage | 4 |
| 0(c) F1: `PoincareFormula` not tied to `Z` | tie to the Jacobian locus or restate; the integral minimal class off that locus is claimed non-algebraic (Engel–de Gaay Fortman–Schreieder, claimed) | later stage | 15 |
| 0(c) F4: S43's `Alg` is abstract | wording in every summary: the cycle side is a script fact | later stage | 16 |
| 0(c): missing witnesses (Künneth model, `NoCuspForms` in degree 1, `PoincareFormula g ⊥` false) | add the lemmas | later stage | 15 |
| 0(c): TauCeti's `sha` must be the classical group | read its definition before using the `sha` input again | later stage | 4 |
| 0(b): Tate's conjecture counts classes over the base field | every rung of T names its field: `E_i × E_i` has `ρ = 3` and a simple pole over `ℚ`, `ρ = 4` and a double pole over `ℚ(i)` | later stage | 3, 5 |
| 0(b): Rouse–Webb: no prime level has `M₂` spanned by eta quotients | E5 is answered by the source: only `S₂(Γ₀(11))` on the ladder; at 37, 389, 5077 no weight-2 eta quotient exists. The rank-`≥ 1` newforms are not eta quotients, which is why CS-L37 needs theta series or modular symbols | later stage (assert by enumeration) | 14; CS-L37, 11 |
| 0(b): the Gross–Kudla sign for `f = g = h` at prime level is the root number | the cycle case is the odd rungs (37, 5077) and its conjectured height is 0; the diagonal cycle with three equal forms does not see rank 2 | construction sheet | CS-R2, 12 |
| 0(b): Cremona's series for `L^{(r)}(1)` assumes order `≥ r` | the series proves nothing about the lower derivatives: exact vanishing at 389 by modular symbols; at 5077, `L′(1) = 0` is Gross–Zagier with a torsion trace, a named input if used | later stage | 7, 11 |
| 0(b): local images have sizes `#E(ℚ_ℓ)[2]`, `2·#E(ℚ₂)[2]`, `#E(ℝ)[2]/2` | the script of stage 4 can check its computed images against these sizes at 2, 11 and `∞` | later stage | 4 |
| 0(b): rank = analytic rank and `Ш` finite at rank `≤ 1` needs three theorems | the `sha` input of S48 names one fact about one curve; its source for the exact order is still `[memory]` | later stage | 4 |
| 0(b): "exactly 3" at 5077a1 is numerical | the package says so wherever the analytic rank of 5077a1 is quoted | later stage | 16 |
| 0(b): the CM count `C(n, k)²` and the value 2 of the mean over `ℚ(i)` are `[hand]` | assert both by script | later stage | 3, 10 |
| Stage 1: the constant term of `θ log u_N` is `−n_N` at every `N` | it is the order of `u_p` at `∞` once `u_p` is a function on `X₀(p)`; the Fricke involution moves it to the cusp 0; the divisor is `n_p((0) − (∞))` | later stage | 6 |
| Stage 1: `dlog u_N` has integer residues | its periods over `Γ₀(N)` lie in `2πi·ℤ`: `γ ↦ (r_N/24)·∫_z^{γz} Ẽ_N dz` is a homomorphism `Γ₀(N) → ℤ` (Dedekind–Rademacher, `[memory]`); modulo `n_p` it is the Eisenstein class | later stage (script on generators at 11, 23, 37) | 7 |
| Stage 1: the coefficients of `θ log u_p` are `−r_p·σ*_p(n)` | the Eisenstein congruence at every rung: a newform of level `p` congruent to `σ*_p` modulo a prime over `n_p` (Mazur, `[memory]`); S35 proved it at 11, where `dim S₂ = 1` | later stage (exact, by modular symbols) | 7 |
| Stage 1 with TauCeti's `isCompl_span_correctedE2_cuspFormSubmodule` | at every prime level, `M₂(Γ₀(p)) = ℂ·dlog u_p ⊕ S₂(Γ₀(p))`: the one form that is not a cusp form is the `dlog` of the eta quotient | pursued (stated in the stage 1 entry; both halves `[Lean]`) | stage 1 |
| Stage 1 holds at every `N`, not only primes | composite levels have more cusps and more units; the orders are TauCeti's `etaQuotientOrder` | out of scope: every curve on the ladder has prime conductor | — |
| Stage 1: `r_N` is twice the denominator of `(N − 1)/12`, `n_N` its numerator | as 691 is the numerator of `B₁₂/24`, `n_N` is the numerator of the constant term of the Eisenstein series normalised to integer higher coefficients: the modulus of the congruence is read off the constant term | pursued at 11 (`eta_arrow_eleven`, with S35); at the other rungs it is the congruence row above | stage 1, 7 |

## Stage 0(a): library scan (26 Nov 2026)

Local: Mathlib and TauCeti at the pin `522d48f` (25 Nov 2026). Upstream: `gh search code` on
`TauCetiProject/TauCeti` (`main`) and the `AxiomMath` organisation. The rate limit stopped one AxiomMath query
("Selmer"), to be repeated in stage 4.

**What exists, by stage.**

| Stage | Needed | Found | Where |
|---|---|---|---|
| 1 | `η′/η` | `logDeriv_eta_eq_E2`: `logDeriv η z = (πi/12)·E2 z` | Mathlib `ModularForms/DedekindEta.lean` |
| 1 | the chain rule for `logDeriv` | `logDeriv_comp` | Mathlib `Analysis/Calculus/LogDeriv.lean` |
| 1 | `E₂(z) − N·E₂(Nz)` | `correctedE2 t`, a `ModularForm` on `Γ₀(t)` of weight 2, with underlying function `E2 − E2 ∣[2] scaleGL t` | TauCeti `EisensteinSeries/WeightTwo/Basic.lean`; also `correctedE2AtLevel` (`Independence.lean`) |
| 6 | the eta multiplier | `etaMultiplier` (`η(γz) = ε(γ)√(cz + d)η(z)`), its values on `S`, `T`, by Dedekind sums (`etaMultiplier_of_c_pos`), and in Kronecker form; `eta_natCast_mul_smul` for `η(δz)` | TauCeti `DedekindEta/Transformation.lean`, `DedekindSum.lean`, `Kronecker.lean`, `ScaledTransformation.lean` |
| 6 | eta quotients on `Γ₀(N)` | `etaQuotient N r`; **the criterion** (`Σr_δ = 2k`, `Σδr_δ ≡ 0`, `Σ(N/δ)r_δ ≡ 0 (mod 24)` ⇒ `f ∣[k] γ = χ(d)f`): `etaQuotient_slash_eq_smul`, `etaQuotientChar`, `etaQuotientModularForm`, `etaQuotientCuspForm`; orders at cusps `etaQuotientOrder` with Ligozat's formula | TauCeti `DedekindEta/Quotient.lean`, `Nebentypus.lean` |
| 6 | the cuspidal index | `cuspidalIndex P = (P − 1)/gcd(P − 1, 12)` | TauCeti `EisensteinIdeal/CuspidalIndex.lean` |
| 4, 9 | 2-descent | `x − T` map, local conditions with base change, Selmer groups `selmerGroup₂`, `selmerGroupA`, finiteness, `pow_rank_le_card_selmerGroup₂`, `two_mul_card_selmerGroup₂_le_card_selmerGroupA` (any finite `S`), `pow_rank_add_one_le_prod` (needs `v(disc f) ≤ 1` everywhere and `y² = f(x)` form) | TauCeti `MordellWeil/` |
| 4, 9 | a worked exact rank | `y² = x³ − x + 1`: `finrank_point_curveX3SubXAddOne = 1`, `E(ℚ) ≅ ℤ`, with the cubic field of discriminant `−23` (`Cubic23`: unit rank 1, class number 1) | TauCeti `MordellWeil/WorkedExamples/X3SubXAddOne/`, `NumberField/WorkedExamples/Cubic23/` |
| 4, 9 | computed cubic fields | discriminants `−23` and `148` only | TauCeti `NumberField/WorkedExamples/` |
| 8 | a point of infinite order on 37a1 | `not_isOfFinAddOrder_curve37a1Point`, `finrank_point_curve37a1_pos` | TauCeti `MordellWeil/WorkedExamples/Curve37a1.lean` |
| 11 | a functional equation at level `N` | `CuspForm.frickeCompletedL`, `frickeCompletedL_functional_equation` (`Λ_N(k − s, f) = i^k Λ_N(s, g)` for a Fricke companion `g`), the `Γ₁(N)` form; Fricke and Atkin–Lehner operators | TauCeti `ModularForms/LFunction/FunctionalEquation.lean`, `ModularForms/Fricke/` |
| 11 | the BSD statement | `WeierstrassCurve.BirchSwinnertonDyer` (`analyticOrderAt_eq_finrank`, `leadingCoeff_eq_bsdQuotient`, for every continuation) | TauCeti `BirchSwinnertonDyer/Statement.lean` |
| 7 | modular symbols | `Manin.lean`, `Hecke/`, `Period/`, `Boundary.lean` | TauCeti `ModularForms/ModularSymbols/`; ours `Manin/LevelN.lean` |
| 3, 5 | Néron–Severi group, Picard number | **not found** (Mathlib, TauCeti pin and `main`, AxiomMath) | ours: S43 `Subtori.lean`, S47 `Intersections.lean`, S48 stage 10 |
| 3 | Rankin–Selberg | **not found** outside ours | ours `RankinSelberg/` (15 files), `S41/RankinSelberg.lean`, `S41/PoleCount.lean` |
| 13 | exterior powers of Hodge structures | **not found**; TauCeti `Geometry/Hodge/` has `Dual/`, `Prod.lean`, `InternalHom/`, `MumfordTate.lean`, `Polarization.lean`, `Mixed/` | |
| 14 | eta quotients as a spanning set | TauCeti's criterion (above); AxiomMath has eta-quotient files in a supersingular-congruences project (`LevelTwoForms/EtaQuotient.lean`) and in ternary period polynomials | |
| — | 389a1, 5077a1, local images at bad primes, `NeronSeveri`, `RankinSelberg` | **not found** on TauCeti `main` by code search | |

**Consequences for the stages.**
- **Stage 1** is short: `logDeriv` of `z ↦ η(Nz)` by `logDeriv_comp`, then `logDeriv_eta_eq_E2` twice; the link to
  `correctedE2` is the identity `(E2 ∣[2] scaleGL t)(z) = t·E2(tz)`.
- **Stage 6** becomes a corollary of TauCeti's criterion at weight 0. With `r₁ = r`, `r_p = −r`, the sum is 0 and
  both congruences say `24 ∣ r(p − 1)`. The character is `(p^{−r}/d)`, trivial for even `r`. So
  `(η(z)/η(pz))^{r_p}` is invariant under `Γ₀(p)` for every prime `p`, and the cusp orders come from
  `etaQuotientOrder`. S48's `etaQuot11` should be identified with `etaQuotient 11 r` as a check. The new content is
  the identification with `cuspidalIndex` and the Eisenstein link of stage 1.
- **Stage 4** is not a template application: see CS-R1. A script first (the cubic field of `f`, the local images at
  2 and 11), then the decision.
- **Stage 11**: `w = −1 ⇒ L(f, 1) = 0` should follow from `frickeCompletedL_functional_equation` at `k = 2`,
  `s = 1`, with `g = w·f`. The analytic half for 37a1 still needs the level-37 newform (CS-L37).
- **Stages 3, 5, 10, 13**: everything on the cycle side is ours; nothing upstream to reuse beyond Hodge structures.

## Stage 1 (E1): the log-derivative of the eta quotient is the Eisenstein series (26 Nov 2026)

`tau-track/TauTrack/S51/EtaLogDeriv.lean`, `[Lean]`, standard axioms only. Named inputs: none. Outline:
`docs/PROOF-OUTLINES.md`, "S51 stage 1".

**Objects.**
- `u_N = (η(z)/η(Nz))^r`, a function on the upper half-plane with no zero and no pole (`N ≥ 1`, `r ≥ 0`).
- `Ẽ_N = E₂(z) − N·E₂(Nz)`, TauCeti's `correctedE2 N`: a modular form of weight 2 on `Γ₀(N)`. As a differential
  `Ẽ_N dz` it lives on the modular curve, with poles only at the cusps.
- `θ = q·d/dq = (2πi)⁻¹·d/dz`.

**Morphisms.**
- `dlog : u ↦ du/u`, a group homomorphism from functions without zeros (under multiplication) to differentials
  (under addition). It turns the divisor of `u` into residues: the order of `u` at a cusp is the constant term of
  `θ log u` there.
- Pullback by `z ↦ Nz` (TauCeti's `scaleGL N`): `dlog (η(Nz)) = N·(dlog η)(Nz)`.

**Result** `[Lean]`.
1. `logDeriv_eta_div_eta_mul`: for every `N ≥ 1` and `z` in the upper half-plane,
   **`logDeriv (η(w)/η(Nw))(z) = (πi/12)·Ẽ_N(z)`**.
2. `logDeriv_eta_div_eta_mul_pow`: `logDeriv u_N = 2πi·(r/24)·Ẽ_N`, that is, **`θ log u_N = (r/24)·Ẽ_N`**.
3. The exponent. `r_N = 24/gcd(N − 1, 12)` (`etaRootExponent`) is twice the denominator of `(N − 1)/12`
   (`etaRootExponent_eq_two_mul_den`), so it is even; and `r_N·(N − 1) = 24·n_N` (`etaRootExponent_mul`), where
   `n_N` is TauCeti's `cuspidalIndex N`, the numerator of `(N − 1)/12`.
4. The expansion (`etaRootExponent_div_mul_coeff_zero`, `div_mul_coeff_correctedE2`, on TauCeti's
   `qExpansion_coeff_correctedE2`): **`θ log (η(z)/η(Nz))^{r_N} = −n_N − r_N·Σ_{n ≥ 1} σ*_N(n)·qⁿ`**, with
   `σ*_N(n) = σ(n) − N·σ(n/N)`.
5. Level 11. S48's `u` is `(η(z)/η(11z))¹²` (`etaQuot11_eq`); `logDeriv u = πi·Ẽ₁₁` (`logDeriv_etaQuot11`).
   `eta_arrow_eleven` sets four statements side by side: `θ log u = Ẽ₁₁/2`; its constant term is `−5`; its
   coefficient of `qⁿ` is `−12·σ*(n)`; and `a(n) ≡ σ*(n) (mod 5)` for the newform (S35). The first is new; the
   second and third are TauCeti's expansion; the fourth is S35's theorem.
6. With TauCeti's `isCompl_span_correctedE2_cuspFormSubmodule`: at every prime `p`,
   **`M₂(Γ₀(p)) = ℂ·Ẽ_p ⊕ S₂(Γ₀(p))`, and `Ẽ_p` is `dlog` of the eta quotient** (up to the constant `πi·r/12`).
   The space of forms at prime level is the cusp forms and one more line, and that line comes from a function
   whose divisor is supported on the two cusps.

**What is not proved here.** Items 1–4 are identities of functions on the upper half-plane and of the expansion of
the Eisenstein series. That `u_p` is a function on `X₀(p)`, and that the constant term `−n_p` is its order at the
cusp `∞` on that curve, is proved at `p = 11` (S48: `etaQuot11_smul`, `tendsto_etaQuot11_mul_qParam`) and is
stage 6 at the other primes.

**The rungs** `[Lean]` (`etaRootExponent_values`, `cuspidalIndex_values`).

| `p` | `(p − 1)/12` | `r_p` | `n_p` | `θ log u_p` |
|---|---|---|---|---|
| 11 | 5/6 | 12 | 5 | `−5 − 12·Σσ*(n)qⁿ` |
| 23 | 11/6 | 12 | 11 | `−11 − 12·Σσ*(n)qⁿ` |
| 37 | 3 | 2 | 3 | `−3 − 2·Σσ*(n)qⁿ` |
| 389 | 97/3 | 6 | 97 | `−97 − 6·Σσ*(n)qⁿ` |
| 5077 | 423 | 2 | 423 | `−423 − 2·Σσ*(n)qⁿ` |

**Worked example: `p = 37`.** `gcd(36, 12) = 12`, so `r = 2` and `n = 3`:
`u = (η(z)/η(37z))² = q⁻³·∏((1 − qⁿ)/(1 − q³⁷ⁿ))²`. On the product side `[hand]`,
`θ log (1 − qⁿ) = −n·qⁿ/(1 − qⁿ)`, and summing over `n` gives `−Σσ(n)qⁿ`; so
`θ log u = −3 − 2(q + 3q² + 4q³ + 7q⁴ + …) + 74(q³⁷ + …)`. The first coefficient where 37 enters is
`σ*(37) = 38 − 37 = 1`. The Eisenstein side `[Lean]` gives the same series. The exponent `q⁻³` and the constant
term `−3` are one number read twice.

**Physical analogy.** `1/η(z) = q^{−1/24}·∏(1 − qⁿ)⁻¹` is the partition function of the oscillators of one free
boson, and `θ log` of a partition function is its mean energy. The exponent `−1/24` is the vacuum energy
(`ζ(−1)/2`). So the order of `u_N` at the cusp, `r·(N − 1)/24`, is a difference of vacuum energies between `r`
bosons at `q^N` and `r` bosons at `q`; `r_N` is the least even number of them for which that difference is an
integer, which is the condition for invariance under `z ↦ z + 1` (level matching). Recorded in
`docs/PHYSICS-LINKS.md` B4. An analogy, not a result.

**Ladder line.** The BSD ladder starts from torsion. The eta quotient gives the class of `(0) − (∞)` in the
Jacobian of `X₀(p)`, killed by `n_p`. At 11 its order is exactly 5 `[Lean]` (S48 stage 5(a)) and
`#E(ℚ)_tors = 5` `[Lean]` (S48 stage 12(b)): the rank-0 rung, where torsion is all there is (rank 0 itself is a
named input, F3). At 37, 389 and 5077 the class has order 3, 97 and 423 and lives in the part of the Jacobian with
rank 0, while the curve of rank `r` lies in the complement (the order is Ogg's, 1973; that the class generates
the rational torsion and that the Eisenstein quotient has rank 0 are Mazur's, 1977; `[source, S]`,
`docs/S51-SOURCES.md` §2; to be made exact by modular symbols in stage 7). The Eisenstein series `Ẽ_p` has the same shape at every rung; what changes with the rank is
the cusp form beside it.

