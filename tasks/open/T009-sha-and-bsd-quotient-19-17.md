# T009: Rank, `Ш` at the exceptional primes, and the BSD quotient for 19a1 and 17a1

Base branch: `deep/2026-12-14-part2` at `f31e480` or later (or `main`, once pull request 21 is merged).
Folder for new files: `tau-track/TauTrack/GenusOneBSD/`. Existing files that may change: none. Size estimate:
3 000–6 000 lines. Written: 14 Dec 2026.

## Goal

This task covers everything that `StrongBSD` for 19a1 and 17a1 needs apart from the Heegner point (task T008).
That means the rank, the large image and local conditions that Kolyvagin's theorem takes, `Ш[p] = 0` at the primes
Kolyvagin does not reach, and the exact BSD quotient. 11a1 is the template (STRUCTURES 1.264–1.267 and 1.278). Its
pieces are listed under each step.

The curves, with their invariants:
- **19a1** (`E19Q`, `BSDLadder/Curve19a1.lean`): `y² + y = x³ + x² − 9x − 15`, `Δ = −19³`.
  - split multiplicative reduction at 19 (`a₁₉ = 1`);
  - rational 3-torsion `T₀ = (5, −10)`;
  - `a₂ = 0`.
- **17a1** (`E17Q`, `BSDLadder/Curve17a1.lean`): `y² + xy + y = x³ − x² − x − 14`, `Δ = −17⁴`.
  - split multiplicative reduction at 17;
  - rational 4-torsion `T₀ = (7, −21)`;
  - `a₂ = −1`.

Both curves already have modularity, continuation to `ℂ`, `L(E, 1) > 0` and analytic rank 0.

## Target statements

1. **Rank 0 and WeakBSD (first milestone; commit it on its own).** `finrank_point_E19Q`, `finrank_point_E17Q`:
   `Module.finrank ℤ E.toAffine.Point = 0`, by a descent.
   - For 19a1, the 3-isogeny from `T₀`, or a 2-descent.
   - For 17a1, the 2-isogeny from `2·T₀`.

   Then `weakBSD_curve19a1`, `weakBSD_curve17a1` through `weakBSD_19a1_iff_finrank_eq_zero` and
   `weakBSD_17a1_iff_finrank_eq_zero` (`BSDBridge/AnalyticCurves.lean`).
   - Template: `BSDLadder/Velu11.lean`, `Szpiro/SelmerBound11.lean`, `Szpiro/ShaFive11.lean`.
2. **Large image.**
   - `galRep_surjective_19a1` for odd `p ≠ 3`: the trace `a₂ = 0` rules out a stable line, and inertia at 19 is a
     transvection since `p ∤ v₁₉(Δ) = 3`.
   - `galRep_surjective_17a1` for every odd `p`: `a₂ = −1`, and `v₁₇(Δ) = 4`.
   - The `TorsionCoeff` forms that Kolyvagin takes.
   - Template: `LargeImage/Curves.lean`, `LargeImage/TorsionCoeffBridge.lean`.
3. **The local condition (h3)** at every finite place of a quadratic field in which `N` splits, for the `p` of
   step 2. Template: `localCondition_curve11a2` (`Index11/ShaAllPrimes.lean`), `localCondition_h3_curve11a2`.
4. **`Ш[N] = 0`.** `DescentClassesVanishAt` at the places above `N`, by the split node. The valuation of `Δ` is
   `3 < 19`, resp. `4 < 17`, so the model is minimal there. Template: `Index11/ShaEleven.lean`
   (`pointRes_classQ_eq_zero_of_unramified_splitNode`).
5. **The small primes.**
   - `Ш[2] = 0` for both curves. Template: `sha_torsionBy_two_E11Q` (`BSDLadder/Velu11.lean`).
   - `Ш[3] = 0` for 19a1, by the 3-isogeny descent. Template: `torsionBy_sha_five_E11Q`
     (`Szpiro/SelmerBound11.lean`).
6. **The BSD quotient.**
   - `#E(ℚ)_tors = 3`, resp. `4`.
   - Tamagawa numbers `c₁₉ = 3`, `c₁₇ = 4`.
   - Every continuation satisfies `L(E, 1) = Ω/3`, resp. `Ω/4`. The values are expected from the tables; confirm
     them by script first.

     Route: `L(f, 1) = 2π∫₀^∞ f(it) dt` is the real elliptic logarithm of `φ(0) − φ(i∞)`, and `φ(0) = T₀` is the
     `T₀` of the Fricke relation (`fricke19`, `fricke17`), of order 3, resp. 4. So `L(E, 1) ∈ (ℤ/3)·Ω`,
     resp. `(ℤ/4)·Ω`, and a numerical bound picks the multiple. The Manin constant comes from the leading terms
     of `x` and `y`.

     Template: `L_curve11a2_one_eq_period_div_five`, `ManinLattice11`.
   - `bsdQuotient_E19Q`, `birchSwinnertonDyer_E19Q_iff : BirchSwinnertonDyer ↔ (Finite Ш → Nat.card Ш = 1)`, and
     the same for 17a1. Template: `BSDLadder/Level11BSDConsolidation.lean`.
7. **General forms where cheap.** Steps 2–6 are instances of statements about a prime level `N` whose `X₀(N)` is
   the curve:
   - large image from one trace and `v_N(Δ)`;
   - `Ш[N] = 0` from the split node;
   - `L(E, 1)/Ω` from the order of `φ(0)`.

   State the general lemma when it costs little more than the instance, and record the others.

## What exists

- `BSDLadder/{Curve19a1, Curve17a1, GenusOneHonda, GenusOneRankZero, GenusOnePositive}.lean` (STRUCTURES 1.260):
  modularity, continuation, `L(E, 1) > 0`.
- `BSDBridge/` (1.278): `AnalyticCurves.lean`, `strongBSD_of_birchSwinnertonDyer`, `natCard_eq_one_of_torsionBy_prime`.
- Round 2 (1.279): `fricke19`, `fricke17` carry `T₀`.
- 11a1, the whole chain:
  - `Index11/ShaAllPrimes.lean`, `ShaEleven.lean`, `ShaTrivial.lean`;
  - `BSDLadder/Level11BSDConsolidation.lean`;
  - `LargeImage/`.

## Acceptance

- `lake build` of the top modules under the cap, exit 0.
- `#print axioms` standard for every numbered target.
- A script (`scripts/numerics/bsd_quotient_19_17.py`) that confirms the invariants:
  - `L(E, 1)/Ω`;
  - the torsion orders;
  - the Tamagawa numbers;
  - the Selmer group orders of the descents.

  It asserts in exact arithmetic where it can; where a value is a float, it is printed and not asserted.

## Report

(Filled in by the implementer.)
