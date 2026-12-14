# T008: Heegner systems over fields of class number one, and the Heegner points of 19a1 and 17a1

Base branch: `deep/2026-12-14-part2` at `f31e480` or later (or `main`, once pull request 21 is merged).
Folders for new files: `tau-track/TauTrack/HeegnerBridge/BaseOne/` (the general part) and
`tau-track/TauTrack/HeegnerBridge/Instances/` (the curves). Existing files that may change: none (restate a private
declaration where you need it, as in round 2). Size estimate: 3 000–8 000 lines. Written: 14 Dec 2026.

## Goal

Kolyvagin's theorem in the corpus (`kolyvagin_over_rat_of_sign_neg_one_of_good`, `Kolyvagin/MainGood.lean`) takes
two inputs from the Heegner side:
- a system `RingClassHeegnerPoints … y_K`;
- hypothesis (h5), `∀ Q, p • Q ≠ y_K`, that the Heegner point `y_K ∈ E(K)` is not divisible by `p`.

(h5) needs `y_K` as an explicit point of `E(K)`. For 11a1 it is the point `(ω, 4ω − 4)` over `ℚ(√−7)`. Its minus
part on the twist `E^{(−7)}` is shown divisible by no `n ≥ 3`, by heights and integral points (`Index11/`).

Round 2 built the systems of 19a1 over `ℚ(√−31)` and 17a1 over `ℚ(√−47)`. There `y_K` is a trace over the Hilbert
class field, of degree 3 and 5 over `K`, and is hard to make explicit. Over a field of class number one, `y_K` is a
single CM value in `E(K)`. 19 and 17 both split in `ℚ(√−2)` (`D = −8`). The other class-number-one Heegner fields
are `D = −67` for 19, and `D = −19, −43, −67` for 17.

The obstacle is the **degenerate conductor one** (`docs/HEEGNER-BRIDGE.md` §9). Over a field of class number one
`[𝔫] = [𝔫']`, so `ringClassHeegnerPointsOfBridge` (T007) does not apply: it takes the non-degeneracy `hnd1`. This
task builds the system without that hypothesis, taking the conductor-one point as data. It then supplies the data
for 19a1 and 17a1, and proves (h5).

## Target statements

0. **Script first**, `scripts/numerics/heegner_base_19_17.py`, in exact arithmetic where it asserts:
   - compute `y_K` for 19a1 and 17a1 over `ℚ(√−2)`. For `N = 19` a Heegner point is `τ₁ = (−26 + √−8)/38`
     (`26² + 8 = 4·19·9`). Use the Eichler integral `Σ aₙ qⁿ / n` and the Weierstrass `℘`-function, or the
     bridge's `q`-expansions;
   - recognise the coordinates in `ℚ(√−2)` and check that the point is on the curve;
   - compute the minus part on the twist `E^{(−8)}`. Find a generator of `E^{(−8)}(ℚ)` modulo torsion, and the
     index of the minus part.

   If an odd prime other than 3 (for 19a1) divides the index, try the other class-number-one fields, and record the
   choice in this file before the Lean work.
1. **General: the base-point structure.** `HeegnerBaseOne B K`, for any `B : ModularBridge N W` and any imaginary
   quadratic `K` in which `N` splits. It generalises `HeegnerBase11` (`Heegner/Level11HeegnerSystem.lean`,
   line 505), and holds:
   - `τ₁`, and `y_K : W(K)` with `pointC τ₁ = y_K` under an embedding `K → ℂ`;
   - the lattice data tying `τ₁` and `N·τ₁` to `O_K` and `𝔫`;
   - the conjugation;
   - integrality.

   Then `ringClassHeegnerPointsOfBase`: `RingClassHeegnerPoints … y_K` from `HeegnerBaseOne`, the Eichler–Shimura
   relation and a `FrickeRelation`, with no non-degeneracy hypothesis.

   The step to change is the one that identifies the Hecke orbit of `τ₁` at conductor `q` with a class in
   `Pic(O_q)` (`hecke_orbit_isHeegnerPoint` uses `hnd` at conductor one). §9 names two routes:
   - the lattice description, as level 11 does with `hlat_top` and `hlat_bot`;
   - a second function separating the two points.

   At conductors `f` with `f²|D| > 4N²`, non-degeneracy is automatic (§9: "not yet a Lean lemma"). Prove it, then
   exclude the small primes, as level 11 does with `{2, 3, 5, 7, 11}`. After that, conductor one is the only
   degenerate case, and T007's `frob_cong_systemPoint` serves every other conductor.
2. **The CM evaluation for each curve**: `heegnerBaseOne19`, `heegnerBaseOne17` over the field chosen in step 0.
   The main proof is `pointC τ₁ = y_K`. Level 11 does it through the `j`-map:
   - `Heegner/Level11JMap.lean`, `Level11Kronecker.lean`, `Level11.lean`, `Level11Neg8.lean`;
   - `j` as a function on the curve;
   - the fibre over `j(τ₁) = j(N·τ₁)`;
   - separating the roots.

   Choose the route that serves both levels. If a level-free statement about genus-one `X₀(N)` is within reach,
   state the general form.
3. **The systems**: `ringClassHeegnerPoints19Base`, `ringClassHeegnerPoints17Base`, of type
   `RingClassHeegnerPoints … E19Q p B₁ … (-1) yK19` for every prime `p`, and likewise for 17. Here `B₁` is finite.
4. **(h5)**: `yK19_not_mem_nsmul`: `∀ Q, p • Q ≠ yK19` for every prime `p ≥ 5` (and `p = 3` if it holds), and
   likewise for 17a1 at every odd prime.
   - Route: the minus part on `E^{(−8)}`, then saturation by heights and integral points, as for 11a1. See
     `Index11/{Twist, Saturation, HeightBound, HeightBoundTwists, IntegralDescent, IntegralPoints, AllPrimes}.lean`.
   - `HeightBound.lean` is already general (`DupBounds`). Generalise `Twist.lean` to any model where it is cheap.
5. **Stretch**: the same for 11a1 through `HeegnerBaseOne`, so that level 11 becomes an instance of the general
   route.

## What exists

- `docs/HEEGNER-BRIDGE.md` (read §8–§9 first), and STRUCTURES 1.273–1.276 and 1.279. Round 2's
  `HeegnerBridge/Congruence/` and `HeegnerBridge/Instances/`: `bridge19`, `fricke19`, `hecke19`, `bridge17`,
  `fricke17`, `hecke17`, `QuadraticSplit.lean`.
- Level 11:
  - the base point: `HeegnerBase11`, `mkRingClassHeegnerPoints`, `heegnerPoints_11a1_Kneg7`;
  - the CM evaluation: `Level11JMap`, `Level11Kronecker`, `Level11`, `Level11Neg8`;
  - (h5): `Index11/`.
- The sign rule: `φ(w_N τ) = w·φ(τ) + φ(0)` with `w` the Atkin–Lehner eigenvalue, so `ε = w = −1` for 17a1 and
  19a1. `HEEGNER-BRIDGE.md` §9 was corrected at the round-2 review.

## Acceptance

- `lake build` of the top modules under the cap, exit 0.
- `#print axioms` standard for `ringClassHeegnerPoints19Base`, `ringClassHeegnerPoints17Base`, `yK19_not_mem_nsmul`,
  `yK17_not_mem_nsmul` and `ringClassHeegnerPointsOfBase`.
- The script of step 0 passes, and its numbers agree with the Lean statements.

## Report

Field choice (from step 0, `scripts/numerics/heegner_base_19_17.py`): **`K = ℚ(√−2)` (`D = −8`, `Kneg2`)** for both curves:
- **19a1**: `τ₁ = (−6 + √−2)/19`, `y_K = (−1 − √−2, −3 − 2√−2)`, `y_K + σ(y_K) = (5, −10) = T₁₉`; minus part maps to `P_m = (17/4, 19/8) = 2 · (9, 19)` on `M19 : Y² = X³ − 2X² − 36X + 118` (odd-prime index `1`, height sieve bound `|X| ≤ 138`).
- **17a1**: `τ₁ = (−7 + √−2)/17`, `y_K = (−√−2, −1 − 2√−2)`, `y_K + σ(y_K) = (7, −21) = T₁₇`; minus part maps to `P_m = (−3, 85)` on `M17 : Y² = X³ − 44X + 7120` (index `1` modulo 2-torsion `(−20, 0)`, height sieve bound `|X| ≤ 5184`).

(Full report to be completed upon finishing the Lean proof.)
