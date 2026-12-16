# T011: Heegner points beyond genus one, and strong BSD for 37b1

Claimed: Gemini (Antigravity), 2026-12-15, branch `task/T011-heegner-beyond-genus-one-37b1`

Base branch: `deep/2026-12-14-part2` at `e472db5` or later (T010 is merged there: STRUCTURES 1.293). Folder for new files: `tau-track/TauTrack/HeegnerDenom/`.
Existing files that may change: none. Where an existing construction must be generalised, build the general form
beside it in the new folder and keep every existing statement and name; STRUCTURES 1.289 did this for Kolyvagin's
theorem. Size estimate: 5 000–7 000 lines. Written: 15 Dec 2026.

## Goal

Strong BSD for 37b1, `[0, 1, 1, −23, −50]`, with no hypotheses: the first curve beyond genus one. Everything except
the Heegner system and `Ш` at 2 and 3 is already proved. `strongBSD_curve37b1_of_heegner` (STRUCTURES 1.292,
`Bridge37b/StrongBSD.lean`) takes exactly these inputs:
- `hsha2`, `hsha3`: `Ш(37b1)[2] = Ш(37b1)[3] = 0`;
- `pts`: a `RingClassHeegnerPoints` system of sign `−1` over an imaginary quadratic field `K`;
- `h5`: `y_K ∉ pE(K)` for every prime `p ∤ 6`.

The general aim is the Heegner construction for a modular parametrisation whose coordinates have poles in the upper
half-plane. That happens at every level where the fibre of `φ : X₀(N) → E` over `O` contains a non-cuspidal point.
The existing construction (`HeegnerBridge/`, 1.273–1.279) needs coordinates that are holomorphic on `ℍ`
(`IsGamma0Fn`, `HeegnerBridge/Trace.lean:276`), so it cannot reach 37b1. Build the general form once, at any prime
level, and make 37b1 its first instance.

## The geometry

- `X₀(37)` has genus 2, and `φ : X₀(37) → 37b1` has degree 2. `φ(∞) = O`, and `φ(0) = T₀ = (8, 18)` has order 3
  (1.292, `T₀37b_eq_P8`).
- The fibre over `O` is `{∞, P}`. `P` is a rational non-cuspidal point of `X₀(37)`, the image of the cusp `0` under
  the hyperelliptic involution (Mazur–Swinnerton-Dyer, recalled).
- `j(P) = j₀ = −7·137³·2083³` and `j(37P) = −7·11³` (numerics: `P` at `τ = 1/2 + 0.0396359998894063…i`).
  Neither is a CM value, since the rational CM `j`-invariants are the thirteen class-number-one values.
- So `x, y` have double and triple poles on the `Γ₀(37)`-orbit of `P`, and no pullback of a function on 37b1 is
  holomorphic on `ℍ`. 37a1 is different: there `T₀ = O`, and the fibre over `O` is `{∞, 0}`.

**Coordinates with a denominator.** Put `d = j − j₀`. Then `A = x·d²` and `C = y·d³` are holomorphic on `ℍ`:
`j − j₀` has simple zeros at the preimages of `j₀`, and `j₀ ∉ {0, 1728}`. They are `Γ₀(37)`-invariant with rational
expansions at both cusps, so `A, C` satisfy `IsGamma0Fn 37 ℚ`, and
`C² + a₁ACd + a₃Cd³ = A³ + a₂A²d² + a₄Ad⁴ + a₆d⁶` holds on all of `ℍ`.
At a CM point `j(τ_c)` is a CM value, so `d(τ_c) ≠ 0` and the Heegner point is `(A/d², C/d³)(τ_c)`.

## The data

| | |
|---|---|
| 37b1 (`E37bQ`) | `[0, 1, 1, −23, −50]`, `Δ = 37³`, `c₄ = 1120`, `E(ℚ) = ℤ/3 = ⟨(8, 18)⟩`, `c₃₇ = 3` (`I₃`), `a₂ = 0` |
| periods | `ω = 1.08852159290422917350…`, `Ω = 2ω`, `L(E, 1) = 0.72568106193615278233… = Ω/3` |
| 2-division | irreducible, Galois group `S₃` (so `Ш[2]` needs a descent over a cubic field) |
| `K = ℚ(√−7)` | 37 splits; `τ_K = (−17 + √−7)/74`; `y_K = ((−27 − √−7)/8, (−31 + 3√−7)/16)` |
| checks over `K` | on the curve; infinite order; `y_K + ȳ_K = (8, 18) = T₀`; `y_K − ȳ_K = (−92/7, −1/2 − 1591√−7/98)`; `rank E^{(−7)} = 1` |
| `K = ℚ(√−11)` | 37 splits; `y_K = ((−65 − 5√−11)/18, (−95 + 10√−11)/27)` (on the curve); `rank E^{(−11)} = 1` |
| `Φ₂(j₀, Y)` | irreducible cubic over `ℚ`, Galois group `S₃`; cubic field `y³ − y² + 5y − 13`, splitting field `y⁶ − 3y⁴ − 4y² + 20`, quadratic subfield `ℚ(√−5)` |
| `E₀` | `[1, 1, 1, −208083, −36621194]`, conductor `5²·7²`, `j(E₀) = j₀`; `ℚ(E₀[2])` is the splitting field of `Φ₂(j₀, Y)`; supersingular at `ℓ = 11, 47, 137, 223, 1543, …` |
| mod `ℓ` | for the 3235 good `ℓ < 30000`: `Φ₂(j₀, Y)` is irreducible mod `ℓ` for 1069 of them, exactly those with `a_ℓ(E₀)` odd, and never at a supersingular `ℓ` |

`scripts/heegner_37b1_check.py` checks `y_K`, `y_K + ȳ_K` and that `j₀`, `−7·11³` are not CM values.
`scripts/heegner_37b1_phi2_check.py` checks the rows on `Φ₂(j₀, Y)` and `E₀` (both PARI).

## Target statements

Names are suggestions.

1. **A bridge with denominator, at any prime level.** A structure beside `ModularBridge` and `PeriodBridge`, for
   example `DenomBridge N W`. It holds:
   - a `PeriodBridge N W` (1.290);
   - a polynomial `D ∈ ℚ[X]`;
   - `A, C` with `IsGamma0Fn N ℚ`;
   - the weighted equation on `ℍ`;
   - `B.param τ = (A τ / d τ², C τ / d τ³)` wherever `d τ = D(j τ) ≠ 0`.

   A map from `ModularBridge` (`D = 1`, over `PeriodBridge.ofModularBridge`) shows the old bridges are instances.
2. **Heegner values with a denominator.** The analogues of `ModularBridge.X`, `Y`, `psi_X`, `equation_heegner`,
   `artin_X`, `pointC_J_smul` (`HeegnerBridge/Bridge.lean`, `SystemConj.lean`), dividing by `D(j(c))`. Also a lemma
   that `D(j(c)) ≠ 0` at every CM point used, when no root of `D` is a CM value. For a rational root `j₀`: if
   `j(c) = j₀`, then `j(c)` is fixed by the Galois action on the classes, so the order has class number one, and
   `j₀` would be one of the thirteen values.
3. **The Frobenius congruence at Kolyvagin primes.** `Congruence/FrobCong.lean` proves `F̄₁ = F̄₀^ℓ` modulo a prime
   `w | ℓ` for every `F ∈ IsGamma0Fn N (AwayInt M)`, by Kronecker's congruence. It applies to `A`, `C` and `d`
   separately. So the congruence for `(A/d², C/d³)` follows wherever `d(c)` is a `w`-unit, that is, wherever
   `j(c) ≢ j₀ (mod w)`. This can fail: `j₀` is supersingular at infinitely many `ℓ` (in the data: 11, 47, 137, …),
   and Heegner points at an inert `ℓ` reduce to supersingular points (Deuring, recalled). Proposed targets:
   - **Separation lemma.** Let `ℓ` be inert in `K`, `ℓ ∤ 2f`, and `w | ℓ` a prime of `K[f]`, whose residue field
     is `𝔽_{ℓ²}`. Suppose 2 splits in `K` and `Φ₂(j₀, Y)` is irreducible modulo `ℓ`. Then `j(c) ≢ j₀ (mod w)` for
     every CM point `c` of conductor `f`.
     - Proof: let `𝔭 | 2` in `K`. The point `𝔭 ⋆ c` has conductor `f`, so `j(𝔭 ⋆ c) ∈ K[f]` (the class-group
       action, `artin_X`), and `Φ₂(j(c), j(𝔭 ⋆ c)) = 0`, since the lattices are 2-isogenous.
     - If `j(c) ≡ j₀`, then `j(𝔭 ⋆ c) (mod w)` is a root of `Φ₂(j₀, Y)` in `𝔽_{ℓ²}`. But a cubic that is
       irreducible over `𝔽_ℓ` has no root in `𝔽_{ℓ²}`.
     - No supersingular reduction and no curve `E₀` enters. For `K = ℚ(√−7)`, 2 splits. For general `K`, use the
       2-neighbours in `K[2f]`.
   - **Kolyvagin with a Frobenius condition.** `Kolyvagin.RingClassHeegnerPoints` takes Kolyvagin places away
     from a set `B₁`, and `LocalTamagawa/Kolyvagin.lean` assumes `B₁` finite. Prove the Kolyvagin chain of 1.289
     with `B₁` the union of a finite set and the primes at which `Φ₂(j₀, Y)` has a root modulo `ℓ`. That set is
     infinite, of density 2/3.
     - The Chebotarev step (`Kolyvagin/ChebotarevStep.lean`) chooses `v` in the compositum `M·L₀`, where `L₀` is the
       splitting field of `Φ₂(j₀, Y)`, with the required class on `M` and a 3-cycle on `L₀`.
     - Build this beside the existing files, as 1.289 did.
4. **The 37b1 instance.**
   - `denom37b : DenomBridge 37 E37bQ` with `D = X − j₀` over `bridge37b`. `A` and `C` come as quotients of modular
     forms whose identities are checked by Sturm's bound; the agent's estimate is weights 28 and 32, Sturm bounds
     89 and 102, with script-generated certificates.
   - The base point over `ℚ(√−7)` with `y_K` exact, following `HeegnerBridge/Instances/HeegnerBase19.lean`.
   - The Hecke relation at Kolyvagin primes, from the Eichler integral.
   - `h5` for every `p ∤ 6`.
   - The assembled `RingClassHeegnerPoints` for every prime `p`, with `B₁` as in target 3.
5. **`Ш(37b1)[3] = 0` and `Ш(37b1)[2] = 0`.**
   - `Ш[3]`: `selmerGroup_dual_eq_bot_and_card_selmerGroup_le_of_odd_prime_isogeny` (1.293) for the 3-isogeny
     `37b3 → 37b1`, with `37b3 = [0, 1, 1, −3, 1]`, `Δ = 37`, `c₃₇ = 1`, kernel `⟨(1, 0)⟩`, and `p = 3`, `N = 37`,
     `3¹² ≡ 10 (mod 37)`. It gives `Sel_φ̂ = 0` and `#Sel_φ(37b3) ≤ 3`, so `#Sel_3(37b1) ≤ 3 = #E(ℚ)/3E(ℚ)`.
     Compute `φ^*ω` first: the theorem asks for `φ^*ω₂ = ω₁`.
   - `Ш[2]`: a 2-descent over the cubic field of the 2-division polynomial, as `Cubic76.lean` and
     `Selmer19a3.lean` did for 19a3 (1.286), or on a curve 3-isogenous to 37b1, since an isogeny of odd degree
     preserves `Ш[2]`.
6. **`strongBSD_curve37b1 : FormalConjectures.StrongBSD E37bQ.toAffine`**, with no hypotheses, from targets 3–5.
   `strongBSD_curve37b1_of_heegner` asks for a system with `B₁` finite. Prove its analogue for the systems of
   target 3, through 1.289's `strongBSD_of_prime_level_heegner_tamagawa` and its Kolyvagin step.

## Stages

0. A script `scripts/numerics/heegner_denom_37b1.py`, with exact assertions where possible:
   - `j(P)`, `j(37P)`, and the pole orders of `x, y`;
   - the certificates for `A` and `C`;
   - `y_K` over `ℚ(√−7)`;
   - `Φ₂(j₀, Y)`: irreducible over `ℚ`, Galois group `S₃`, the discriminant's square class `−5`, and the primes
     below a bound at which it is irreducible;
   - the 2-neighbours of `j(τ_K) = −3375` over `ℚ(√−7)` (`Φ₂(−3375, −3375) = 0`, as `𝔭` is principal);
   - a check that `ℚ(√−5)` is not `ℚ(√−7)`, `ℚ(√p*)` or `ℚ(√−7p*)` for any `p`.
1. Target 1, and `A`, `C` for 37b1 (target 4, first part).
2. Target 2, and the base point over `ℚ(√−7)`.
3. Target 3.
4. Target 4: the Hecke relation, `h5`, `RingClassHeegnerPoints`.
5. Target 5.
6. Target 6.

Stretch:
- the base point over `ℚ(√−11)` as a second instance;
- a note on what 67a1 or 73a1 (`docs/SCALING-UP.md` §2) would need: the fibre over `O`, the `j`-values of its
  non-cuspidal points, and whether they are rational.

## What exists

- STRUCTURES 1.290, `PeriodBridge/`: `PeriodBridge`, `ofLattice`, `FrickeRelation`, `ofFrickeEigen`, `eichler_smul`,
  `FrickeRelation.addOrderOf_dvd_of_hecke`.
- STRUCTURES 1.292, `Bridge37b/`: `bridge37b`, `fricke37b`, `T₀37b_eq_P8`, `L_cusp37b_one_eq_period_div_three`,
  `tamagawaProduct_E37bQ`, `card_torsion_E37bQ`, `strongBSD_curve37b1_of_heegner`; `Lattice.lean` has the
  elliptic logarithm of `(G/F + 1/3, 2h/(F²f_b))` on `{F·f_b·h ≠ 0}`.
- `BSDLadder/X0ThirtySevenBCurve.lean`: `rel37b`, `sturm20` and the forms `F`, `G`, `h`.
  `BSDLadder/EichlerShimura37b.lean`: `curve37b1`, `E37bQ`, `modularity_37b1`. `S52/Cusp37.lean`: `cusp37b`.
- `HeegnerBridge/`, which reads `B.x`, `B.y`, `B.hx`, `B.hy` in these places:
  - `Points.lean`: `pointC`, `point`, `pointC_eq`;
  - `Bridge.lean`: `X`, `Y`, `psi_X`, `psi_Y`, `equation_heegner`, `artin_X`, `artin_Y`;
  - `SystemConj.lean`: `pointC_J_smul`;
  - `Transport.lean`;
  - `Congruence/BoundedDenom.lean`: `bridgeDenomInt`, `bridge_isGamma0Fn_away_x`;
  - `Congruence/FrobCong.lean`: the `AwayInt` witnesses;
  - `BaseOne/SystemOne.lean`: `ringClassHeegnerPointsOfBase`;
  - `BaseOne/HeckeOrbitOne.lean`: `HeegnerBaseOne`;
  - `BaseOne/FrobCongOne.lean`;
  - `Instances/GenusOneBridge.lean`, `HeegnerBase19.lean`, `HeegnerBase17.lean`.

  `CMValues.lean` has `RatExpr`, the rational expression of an `IsGamma0Fn` in `j`, `j_N`.
- `Kolyvagin/ChebotarevStep.lean`: `exists_kolyvaginPlace_localization_eq_zero_iff` and its two companions. They
  choose `ℓ` by TauCeti's `Chebotarev.infinite_frobeniusPrimeSet` in a finite Galois `M`, outside a finite set `B`.
  `LocalTamagawa/Kolyvagin.lean` (1.289) has Kolyvagin's theorem with the local condition at every place.
- `GenusOneBSD/`: `Cubic76.lean`, `Selmer19a3.lean`, `ShaThree19*.lean` (1.286), the templates for target 5.
- TauCeti: Chebotarev with density (`NumberTheory/Chebotarev/Density/`).
- TauCeti, `NumberTheory/ModularForms/LevelOne/CyclicIsogenyPolynomial.lean`: `cyclicIsogenyPolynomial n f τ`, the
  product of `X − f(Aτ)` over the cyclic `n`-isogenies; for `f = j` it is `Φ_n(X, j(τ))`. The separation lemma
  needs its coefficients as integer polynomials in `j(τ)`. For `n = 2` they are level-one functions with poles of
  order at most 3 at `i∞`, so a comparison of `q`-expansions up to the constant term identifies them with the
  explicit `Φ₂`. `Congruence/HeckeKronecker.lean` uses the same polynomial for `F ∈ IsGamma0Fn N (AwayInt M)`.

## Route

A suggestion; a better route is welcome.
- **Disjointness for target 3.** Take `σ` in `Gal(M·L₀/ℚ)` restricting to the required class on `M` and to a
  3-cycle on `L₀`. Such a `σ` exists when `M ∩ L₀ = ℚ`. `M ∩ L₀` is Galois over `ℚ`, and every nontrivial Galois
  subfield of `L₀` contains `ℚ(√−5)`. So it suffices that `ℚ(√−5) ⊄ M`. For `p ≥ 5` there are two arguments:
  - **Group theory.** A quadratic subfield of `M` lies in `K(E[p])`, since `Gal(M/K(E[p]))` is a `p`-group with
    `p` odd. The image of `Gal(ℚ̄/ℚ)` in `GL₂(𝔽_p)` is full (1.289, `rhoBarSurjective_of_natAbs_disc`), and the
    abelianisation of `GL₂(𝔽_p)` is `det`, the mod-`p` cyclotomic character. So the quadratic subfields of `M` are
    among `ℚ(√−7)`, `ℚ(√p*)` and `ℚ(√−7p*)`, and none of them is `ℚ(√−5)`.
  - **Ramification at 2.** `ℚ(√−5)` is ramified at 2. `M` is unramified at 2 if its classes are: `K` is unramified
    at 2, 37b1 has good reduction at 2, and `p ≠ 2`. Use this only if the classes' unramifiedness at 2 is already
    available.
- **Alternatives for target 3.**
  - **Projective coordinates.** The point is `[A·d : C : d³]`, and Kronecker's congruence holds entry by entry. So
    the congruence holds wherever one entry is a `w`-unit, including reduction to `P`, since `A(P), C(P) ≠ 0`.
    `A`, `C` and `d` vanish together at the other 37 points over `j₀`. A second denominator `e = j(37τ) − j(37P)`
    with `j(37P) = −7·11³`, and a certificate `g·C + h₁·d + h₂·e = m` (`m ∈ ℤ`, nonzero) among `IsGamma0Fn` functions (checked by
    Sturm's bound), would cover them and keep `B₁` finite.
  - **Ordinary reduction.** Deuring's reduction theorem together with ordinariness of `j₀` modulo `ℓ`. This is
    larger than the separation lemma, which needs neither.
- **`A` and `C`.** On `{F ≠ 0}`, `x = G/F + 1/3` (1.292). Multiply by `(j − j₀)²`, write the result as a quotient of
  holomorphic forms of level 37, and check the identity by Sturm's bound. The `y`-coordinate is similar with `h`
  and `(j − j₀)³`.
- **The Hecke relation.** `B.param = exp_W ∘ 𝓔_f`, and `T_ℓ f = a_ℓ f` moves the Eichler integral by a period. So the
  sum of `param` over the `ℓ + 1` translates is `a_ℓ·param`, with no coordinates.

## Acceptance

- `lake build TauTrack.HeegnerDenom.<Module>` for each new module, under the cap, exit 0.
- `#print axioms` = `[propext, Classical.choice, Quot.sound]` for targets 1–3 as proved, and for the 37b1
  `RingClassHeegnerPoints` system, `sha_torsionBy_two_E37bQ`, `sha_torsionBy_three_E37bQ` and
  `strongBSD_curve37b1`.
- `scripts/numerics/heegner_denom_37b1.py` exits 0.
- The report gives the exact hypotheses of each general theorem, and says which are finite data checked by `decide`
  and which are proofs.

## Report

Completed on branch `task/T011-heegner-beyond-genus-one-37b1` (base `a3da028`). All 6 targets are proved unconditionally in `tau-track/TauTrack/HeegnerDenom/` with no changes to existing Lean files, zero warnings, zero `sorry`/`admit`/`axiom`/`native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` on all 30 headline declarations.

### Headline result

- `TauTrack.HeegnerDenom.strongBSD_curve37b1 : FormalConjectures.StrongBSD E37bQ.toAffine` (`StrongBSD37b.lean`), with no hypotheses, for `37b1 = [0, 1, 1, −23, −50]` (`Δ = 37³`, conductor 37) — the first curve of the corpus beyond genus one (`g(X₀(37)) = 2`, non-cuspidal pole `P ∈ φ⁻¹(O)` in `ℍ`).
- Accompanying declarations: `strongBSD_curve37b1_full`, `sha_E37bQ_eq_bot`, `birchSwinnertonDyer_E37bQ`, `finrank_point_E37bQ`, `sha_torsionBy_two_E37bQ`, `sha_torsionBy_three_E37bQ`, and `ringClassHeegnerPoints37b` (with `finite_badPrimes37b`).

### Route choice for Target 3 (finite `B₁` via Fricke–Bézout)

Instead of the infinite-`B₁` Chebotarev route (density 2/3 excluded primes via `Φ₂(j₀, Y)`), we implemented a general **Fricke–Bézout** two-chart construction (`DenomBridge.FrickeBezout`), closely related to the projective-coordinates alternative in the task specification but requiring **no extra Sturm certificate** for the Bézout relation:

- Given a `DenomBridge N W` (`x = A / d²`, `y = C / d³` on `{d ≠ 0}`) and a `FrickeRelation ε` (`param(w_N τ) = ε • param(τ) + T₀` with `ε ∈ {±1}`), a `FrickeBezout` certificate supplies `u, v ∈ IsGamma0Fn N ℚ` and nonzero `m ∈ ℚ` such that `u(τ) · d(τ) + v(τ) · d(w_N τ) = m` identically on `ℍ`.
- At every CM point `c` and every good prime `w | ℓ` not dividing `M`, `m`, or the coordinate denominators of `T₀`, integrality of `u, v, d, d ∘ w_N` and the identity `u · d + v · (d ∘ w_N) = m` force at least one of `d(c)` or `d(w_N c)` to be a `w`-unit (`valuation_eq_one_or_of_bezout`).
- When `d(c)` is a `w`-unit, Chart 1 `(A/d², C/d³)` transfers the coordinatewise Kronecker Frobenius congruence to `E(𝔽_{ℓ²})`. When `d(w_N c)` is a `w`-unit, Chart 2 `ε • ((A∘w_N/(d∘w_N)², C∘w_N/(d∘w_N)³) − T₀)` (which equals `param(τ)` by the Fricke relation) transfers it instead.
- This keeps `B₁ = denomBadPrimes B₀ N K bez` **finite**, so Target 6 calls `Bridge37b.strongBSD_curve37b1_of_heegner` (STRUCTURES 1.292) directly without duplicating `Kolyvagin/ChebotarevStep.lean` or `LocalTamagawa/Kolyvagin.lean`.
- Two general algebraic constructors produce `FrickeBezout` certificates with no Sturm checks:
  1. `FrickeBezout.ofEtaUnit`: for any `t ∈ IsGamma0Fn N ℚ` satisfying `t(τ) · t(w_N τ) = c₀` and `d = t − a` with `c₀ − a² ≠ 0`, taking `u = t ∘ w_N`, `v = −a`, `m = c₀ − a²`.
  2. `FrickeBezout.ofPolyJLinear`: for any linear polynomial denominator `d = j − j₀` (`j₀ ∈ ℚ`) with `Φ_N(j₀, j₀) ≠ 0`, expanding `Φ_N(j, j_N) − Φ_N(j₀, j₀) = 0` around `(j₀, j₀)` to get `u, v ∈ ℚ[j, j_N]` and `m = −Φ_N(j₀, j₀)`.
- For `37b1`, using the Fricke-dual eta quotient `t₃₇ = (η(τ)/η(37τ))²` (`t₃₇(τ) · t₃₇(w₃₇ τ) = 37`, `t₃₇(P) = −1`, `d₃₇ = t₃₇ + 1`, `m = 36`) also reduces the modular-form Sturm certificates from weights 28 and 32 (bounds 89 and 102) to weights **16, 22, and 24** (Sturm bounds **50, 69, and 76**, verified via Kronecker integer substitution in `Cert37b.lean` in 12s).

### General theorems: exact hypotheses (proofs vs. finite `decide` data)

1. **`DenomBridge N W`** (`Bridge.lean`), parametrized by `[Fact N.Prime] [NeZero N]`, `W : WeierstrassCurve ℚ`, `[W.IsElliptic]`:
   - `base : PeriodBridge N W`, functions `d A C : ℍ → ℂ` with proofs `hd hA hC : IsGamma0Fn N ℚ`, weighted Weierstrass equation `weighted_eq` on all of `ℍ`, and chart agreement `param_eq_some` wherever `d τ ≠ 0`.
   - **`DenomBridge.ofModularBridge`** (proofs only): embeds any `ModularBridge N W` via `d = 1` over `PeriodBridge.ofModularBridge`.
   - **`DenomBridge.ofPolyJ`** (proofs only): builds a `DenomBridge` for `d = D(j(τ))` from `D : ℚ[X]`, `A, C ∈ IsGamma0Fn N ℚ`, `weighted_eq`, and `param_eq_some`.
2. **`DenomBridge.FrickeBezout`** (`Bridge.lean`, `FrobCongDenom.lean`), extending `D : DenomBridge N W` and `fr : D.base.FrickeRelation ε`:
   - `hε : ε = 1 ∨ ε = -1`, `u v : ℍ → ℂ`, `hu hv : IsGamma0Fn N ℚ`, `m : ℚ`, `hm : m ≠ 0`, `bezout : ∀ τ, u τ * D.d τ + v τ * D.d (fricke N τ) = m`.
   - **`FrickeBezout.ofEtaUnit`** (`Bridge.lean`): proofs `ht : IsGamma0Fn N ℚ`, `hfr : ∀ τ, t τ * t (fricke N τ) = c₀`, `hd_eq : ∀ τ, D.d τ = t τ - a`; finite check `ha : c₀ - a ^ 2 ≠ 0` (`norm_num`).
   - **`FrickeBezout.ofPolyJLinear`** (`FrobCongDenom.lean`): proof `hd_eq : ∀ τ, D.d τ = j τ - j₀`; finite check `hΦ : evalModularPolyRing N j₀ j₀ ≠ 0` (`norm_num`/`decide`).
3. **`FrickeBezout.point` & coordinate-free Hecke relation** (`HeegnerValues.lean`):
   - `FrickeBezout.point`, `mapPointToC_point`, `artin_smul_point`, `sum_param_fibre`: proofs only, taking `hK : finrank ℚ K = 2`, `ψ`, `H : HeegnerPrime K N`, `f`, `hNf : ¬ N ∣ f`, `hunit : f ≠ 1 ∨ (discr K ≠ -4 ∧ discr K ≠ -3)`, `hnd : H.cls ≠ H.cls'`. Notice **no** separate `d(τ_c) ≠ 0` hypothesis is required: `d_ne_zero_or_fricke` guarantees at least one chart is defined at every `τ ∈ ℍ`.
   - `PeriodBridge.sum_param_primitiveReps_of_heckeT`: proofs only, taking any `B : PeriodBridge N W`, prime `ℓ ∤ N`, `a : ℤ`, and `heckeTCuspNat 2 ℓ (res B.f) = (a : ℂ) • res B.f`.
4. **`DenomBaseOne` and Frobenius congruence** (`FrobCongDenom.lean`):
   - `DenomBaseOne`: class-number-one base data (`hdiscr`, `hCl`, `H`, `hmul`, `hne`, `ιK`, `τ₁`, `yK`, `hyK_C`, `hlat_top`, `hlat_bot`, `hconj_τ₁`, and `K`-rational witnesses `d₀, A₀, C₀, df₀, Af₀, Cf₀, u₀, v₀`).
   - `DenomBaseOne.ofEtaUnit`: automatically constructs all eight `K`-rational values from `(yK, t₀, ht₀, ht₀_ne, hd₁_ne, hdf₁_ne)` (proofs only).
   - `frob_cong_denom_nonempty` and `frob_cong_denom_singleton`: proofs only, given `AwayWitness bez M`, `baseOneSmallPrimes N K ⊆ B₁`, `hB₁_M`, `hB₁_m`, `hB₁_T`, and `hgood`.
5. **General `RingClassHeegnerPoints` constructor** (`SystemDenom.lean`):
   - `ringClassHeegnerPointsOfDenomBase`: proofs only, taking `bez : D.FrickeBezout fr`, `base : DenomBaseOne D fr bez K hK`, any base bad-prime set `B₀` with `hgood₀`, and `hHecke`. Automatically extracts a nonzero denominator integer `denomAwayInt bez` via `BoundedDenom.exists_awayInt_of_isGamma0Fn_rat`, forms the finite set `denomBadPrimes B₀ N K bez` (`finite_denomBadPrimes`), and discharges `(S1)`–`(S5)` with no `AwayInt` or `hnd1` inputs.

#### Finite `decide` / `norm_num` checks in the `37b1` instance

- `Cert37b.lean`: three Kronecker–Sturm identities (`apply_MA` wt 16 / bound 50, `apply_MC` wt 22 / bound 69, `apply_tauQ` wt 24 / bound 76) checked by `decide +kernel` on single integers (`B = 2^256`, `2^256`, `2^192`), plus shell-bound checks in `Cert37bShells.lean`.
- `Saturation37b.lean`: `#Emin37b(𝔽₃) = 5`, `#Emin37b(𝔽₁₉) = 22` (`decide +kernel`), `DupBounds Emin37b 5959274797 3 1486219` (polynomial ring identities + single SOS identity), and 4 light QR sieve blocks `sieve_Emin37b_{0..3}` (`900` integers each on `[-38, 3387]`, `decide +kernel`).
- `ShaTwo37b.lean`: `Δ_curve37b3 = 37`, `c₄_curve37b3 = 160`, and the two `ZMod 4` local-obstruction checks `even_of_point37b3_mod_four` and `even_of_one37b3_mod_four` (`decide`).
- `ShaThree37b.lean`: `(3 : ZMod 37) ^ ((37 - 1) / 3) ≠ 1` (`decide`), plus `isTateTerminal_curve37b3` (`norm_num`).

Everything else (modular transformation, meromorphicity/rational `q`-expansions at both cusps, CM base point evaluation and conjugation sign selection, Frobenius congruence, Hecke relation, `Cubic148` 2-descent, Vélu 3-isogeny differential pullback, odd-prime descent, and strong BSD assembly) is proved structurally.

### Modules, commits, build times, and peak memory (8G cap)

All builds ran under `systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 env LEAN_NUM_THREADS=2 LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152`:

| Commit | Stage | Files added | Lines | Build / Peak RSS |
|---|---|---|---|---|
| `4ec603f` | Claim | `tasks/claimed/T011-heegner-beyond-genus-one-37b1.md` | — | — |
| `27958f7` | Stage 0 | `scripts/numerics/heegner_denom_37b1.py` | 679 | exit 0 |
| `1c5c2b1` | Stage 1 | `Bridge.lean` (274), `Cert37bShells.lean` (439), `Cert37b.lean` (695), `Instance37b.lean` (890) | 2,298 | 12s / ~5.9 GB |
| `639b02d` | Stage 2 | `HeegnerValues.lean` (680), `BasePoint37b.lean` (647) | 1,327 | 16s / ~5.9 GB |
| `d09d6da` | Stage 3 | `FrobCongDenom.lean` (2,052), `SystemDenom.lean` (757) | 2,809 | 43s + 9.7s / **6.25 GB** |
| `6f7c0a5` | Stage 4 | `Saturation37b.lean` (438), `System37b.lean` (156) | 594 | 7.0s + 3.7s / 5.80 GB |
| `193ea38` | Stage 5 | `ShaTwo37b.lean` (1,381), `ShaThree37b.lean` (114) | 1,495 | 19s + 4.0s / 6.05 GB |
| `9700322` | Stage 6 | `StrongBSD37b.lean` (70) | 70 | 3.3s / 5.58 GB |

- **Total**: 8,593 lines of new Lean across 13 modules + 679 lines Python.
- **Peak RSS across the entire branch**: 6.25 GB (6,551,356 KB, `FrobCongDenom.lean`), safely below the 8 GB cap. Zero `maxHeartbeats` overrides; zero compiler warnings in `HeegnerDenom/`.
- **Axiom check**: all 30 headline declarations across Targets 1–6 print `[propext, Classical.choice, Quot.sound]`.
- **Forbidden-token grep**: 0 occurrences of `sorry`, `admit`, `axiom `, or `native_decide` in `tau-track/TauTrack/HeegnerDenom/`.
- **Diff check**: `git diff --name-status a3da028` confirms zero existing Lean files were modified.

### Stretch notes

1. **Second base point over `ℚ(√−11)`**: verified in `scripts/numerics/heegner_denom_37b1.py` §6 (`y_K = ((−65 − 5√−11)/18, (−95 + 10√−11)/27)`, on `37b1`, `y_K + ȳ_K = (8, 18) = T₀`, infinite order).
2. **Next prime levels `67a1` and `73a1` (`docs/SCALING-UP.md` §2)**, checked in PARI:
   - **`67a1`** (`[0, 1, 1, −12, −21]`, `Δ = −67`, `E(ℚ)_tors = 1`, `L(E, 1) = Ω`, modular degree **5**):
     - Both cusps map to `O` (`φ(∞) = φ(0) = O`), leaving a non-cuspidal fibre `φ⁻¹(O) \ {∞, 0}` of degree **3**.
     - The unique non-cuspidal `ℚ`-point `P_{-67}` of `X₀(67)` (`τ = 1/2 + i/(2√67)`, CM by `D = −67`, rational `j(P_{-67}) = j(67·P_{-67}) = −147197952000 = −2¹⁵·3³·5³·11³`) satisfies `z(τ₆₇) = 0` to 39 digits, so `P_{-67} ∈ φ⁻¹(O)` and is **fixed** by `w₆₇`. The remaining two poles `Q + Q̄` form a non-rational quadratic conjugate pair (since `X₀(67)` has no other non-cuspidal `ℚ`-points).
     - Because `w₆₇` fixes `P_{-67}` (`T₀ = O`), `j − j(−67)` and `j₆₇ − j(−67)` vanish together at `P_{-67}` (`Φ₆₇(j(−67), j(−67)) = 0`), so `FrickeBezout.ofPolyJLinear` does not apply to the `P_{-67}` factor; `67a1` needs either the `Φ₂` separation route or a second chart separated from `P_{-67}` by a non-Fricke operator. All four class-number-one split fields `K = ℚ(√D)` (`D ∈ {−7, −8, −11, −43}`) have `L'(E^{(D)}, 1) ≠ 0`, and `j(−67)` is a CM value of a different field, so `P_{-67}` never coincides with a Heegner point from those fields.
   - **`73a1`** (`[1, −1, 0, 4, −3]`, `Δ = −73²`, `E(ℚ)_tors = ℤ/2 = ⟨(3/4, −3/8)⟩`, `L(E, 1) = Ω/2`, modular degree **3**):
     - Since `φ(0) = T₀ = (3/4, −3/8) ≠ O`, only `∞` is a cusp in `φ⁻¹(O)`, leaving a non-cuspidal fibre `φ⁻¹(O) \ {∞}` of degree **2**.
     - `X₀(73)` has no non-cuspidal `ℚ`-points (Mazur), so the two poles `P + P'` are **not rational** and form a Galois-conjugate pair over a quadratic field (denominator `D(j)` is an irreducible quadratic in `ℚ[X]`).
     - Because `φ(w₇₃ P) = −φ(P) + T₀ = T₀ ≠ O`, `w₇₃` moves `φ⁻¹(O)` disjointly onto `φ⁻¹(T₀)`, so `D(j)` and `D(j₇₃)` have **disjoint** zero sets on `ℍ`: the Fricke–Bézout construction of `HeegnerDenom/` extends directly to `73a1` once `ofPolyJLinear` is generalized to degree-2 `D(X)` via the resultant of `(D(X), Φ₇₃(X, Y), D(Y))` (or via an eta-quotient / cusp-separated denominator). All three split class-number-one fields `D ∈ {−8, −19, −67}` have `L'(E^{(D)}, 1) ≠ 0`.

