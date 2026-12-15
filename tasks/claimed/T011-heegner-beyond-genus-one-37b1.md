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
