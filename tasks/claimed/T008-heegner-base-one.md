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

All main targets of T008 (steps 0–4) are proved unconditionally in `tau-track/TauTrack/HeegnerBridge/BaseOne/` and `tau-track/TauTrack/HeegnerBridge/Instances/` with zero `sorry`, zero `axiom`, zero `native_decide`, and zero modifications to existing Lean files (`ModularBridge`, `FrickeRelation`, and `RingClassHeegnerPoints` are unchanged).

### Field choice and stages completed

0. **Step 0 (`scripts/numerics/heegner_base_19_17.py`, committed at `37dbe59`)**:
   - Chosen class-number-one Heegner field: **`K = Kneg2 = ℚ(√−2)` (`D = −8`)** for both curves (no fallback fields needed).
   - **19a1**: `τ₁ = (−6 + √−2)/19 = (−12 + √−8)/38`, `y_K = (−1 − √−2, −3 − 2√−2)`, `y_K + σ(y_K) = (5, −10) = T₁₉`, minus part mapping to `P_m = (17/4, 19/8) = 2 · (9, 19)` on `M19 : Y² = X³ − 2X² − 36X + 118` (odd-prime index `1`, all integral points with `|X| ≤ 150` are `(1, 9) = 3G` and `(9, 19) = G`).
   - **17a1**: `τ₁ = (−7 + √−2)/17 = (−14 + √−8)/34`, `y_K = (−√−2, −1 − 2√−2)`, `y_K + σ(y_K) = (7, −21) = T₁₇`, minus part mapping to `P_m = (−3, 85)` on `M17 : Y² = X³ − 44X + 7120` (index `1` modulo 2-torsion `(−20, 0)`, all integral points with `|X| ≤ 5300` are `(−20, 0)`, `(−3, 85)`, and `(48, 340) = −P_m + (−20, 0)`).
   - Exact assertions verify the cleared modular identities (`u₁₉`, `u₁₇`, and `E₄(z)/E₄(Nz)` through Sturm bounds `33, 40` for `19a1` and `33, 39` for `17a1`), exact Bézout GCD root uniqueness over `ℚ(√−2)`, and all twist/integral-point data. High-precision `mpmath` evaluations agree to `> 30` digits (printed, not asserted).

1. **Step 1 — General class-number-one Heegner bridge (`HeegnerBridge/BaseOne/`)**:
   - `HeckeOrbitOne.lean`: defines `HeegnerBaseOne B F K hK` for any prime `N`, any `B : ModularBridge N W`, `F : B.FrickeRelation ε`, and class-number-one imaginary quadratic `K` in which `N` splits. Defines `baseOneSmallPrimes N K` (`p_v² |D| ≤ 4N²`, finite) and proves automatic non-degeneracy `cls_ne_cls'_of_nonempty` via `NonDegenerate.cls_ne_cls'_of_lt`. Proves the level-free conductor-1 Hecke-orbit theorem `hecke_orbit_isHeegnerPoint_one` via the coprime-ideal identity `(H.𝔫' ∩ O_q) * (q * I) = (H.𝔫' ∩ O_q) ⊓ (q * I)` and TauCeti's `isProperFractionalIdeal_iff_isUnit_of_finrank_eq_two` + `jPicOfEmbedding_mkPic_eq`, yielding `sum_hecke_one_eq_sum_heegnerTau` and `exists_primitiveRep_isHeegnerPoint_one_base`.
   - `FrobCongOne.lean`: proves level-free Frobenius congruence `(S3)` without `hnd1` at both nonempty `s.erase q` (`frob_cong_nonempty_of_away`) and degenerate singleton `s = {q}` (`frob_cong_singleton_of_away`, lifting `kroneckerQuot` values via monic equations over `(AwayInt M)[j(τ₁)]` into `SeparableClosure K` and reducing in `AlgebraicClosure Kw` without requiring `D(j(τ₁)) ≠ 0`).
   - `SystemOne.lean`: defines `baseSystemPoint` branching on `s.Nonempty`, verifies `(S1)–(S5)`, and exports both `ringClassHeegnerPointsOfBaseAway` (explicit denominator `M`) and `ringClassHeegnerPointsOfBase` (automatic denominator `bridgeDenomInt B`).

2. **Steps 2 & 3 — CM evaluations and Heegner systems (`HeegnerBridge/Instances/`)**:
   - `SplitNeg2.lean`: `hdiscr_Kneg2`, `hCl_Kneg2`, `ιKneg2`, `galConjKneg2`, integral basis `𝓞 Kneg2 = ℤ[ω]`, `E₄_tau0Neg2_ne_zero`, `E₆_tau0Neg2_ne_zero`, and splitting/lattice proofs `H19Neg2`, `H17Neg2`, `hlat_top_{19,17}`, `hlat_bot_{19,17}`.
   - `BaseOneModularCert.lean`: reusable level-`N` Eisenstein forms (`e4Form`, `e4NForm`, `e6Form`, `e6NForm`), two-factor eta products (`etaTwoForm`), and Kronecker-certificate Sturm helpers (`modularForm_eq_of_cert`).
   - `HeegnerBase19.lean`: Kronecker-certified Sturm identities on `Γ₀(19)` (weight 8 nonvanishing of `φ₁₉`, weight 20 `u₁₉ = 10 − 4x − y`, weight 24 `E₄(z)/E₄(19z)`), `SL₂(ℤ)` evaluation at `γ₁₉ = (−1, 0; 3, −1)`, Bézout elimination isolating `yK19 = (−1 − ω, −3 − 2ω)`, producing `heegnerBaseOne19` and `ringClassHeegnerPoints19Base`.
   - `HeegnerBase17.lean`: Kronecker-certified Sturm identities on `Γ₀(17)` (weight 10 nonvanishing of `φ₁₇`, weight 22 `u₁₇ = x² + 22x + 8y − 35`, weight 26 linear-in-`(x, y)` `E₄(z)/E₄(17z)` relation), `SL₂(ℤ)` evaluation at `γ₁₇ = (−1, 1; 2, −3)`, Bézout elimination isolating `yK17 = (−ω, −1 − 2ω)`, producing `heegnerBaseOne17` and `ringClassHeegnerPoints17Base`.

3. **Step 4 — `(h5)` saturation (`BaseOne/QuadTwist.lean`, `Instances/Saturation19.lean`, `Instances/Saturation17.lean`)**:
   - `QuadTwist.lean`: general `quadTwist (W : WeierstrassCurve ℤ) (D : ℤ)` for arbitrary `W` (including `W.a₁ ≠ 0`), anti-equivariant `quadTwistEquiv`, torsion-free-independent `ne_nsmul_of_twistEquiv_sub`, and odd-`n` generator reduction `ne_nsmul_two_nsmul_of_odd`.
   - `Saturation19.lean`: `M19 = ⟨0, −2, 0, −36, 118⟩`, `G19 = (9, 19)`, `2 • G19 = Pm19`, torsion-free via `#M19(𝔽₅) = 9`, `#M19(𝔽₇) = 7`, `DupBounds M19 109744 15 3257` giving height bound `|X| ≤ 140`, sieve leaving `[1, 9]` (`(1, 9) = 3 • G19`), proving `yK19_not_mem_nsmul` for every odd prime `p` (including `p = 3`).
   - `Saturation17.lean`: `M17 = ⟨0, 0, 0, −44, 7120⟩`, `Pm17 = (−3, 85)`, `T2_M17 = (−20, 0)`, `#M17_tors ∣ 4` via `#M17(𝔽₃) = 4` + `4 • Pm17 ≠ 0` giving `¬ IsOfFinAddOrder Pm17`, `DupBounds M17 5473632256 10 58985` giving height bound `|X| ≤ 5020`, single-block sieve leaving `[−20, −3, 48]`, proving `yK17_not_mem_nsmul` (every odd prime `p`), `yK17_not_mem_two_nsmul` (mod 3), and `yK17_not_mem_prime_nsmul` (every prime `p`).

4. **Step 5 (stretch — level 11 via `HeegnerBaseOne`)**: not implemented here, as `heegnerPoints_11a1_Kneg7` already exists and priority is the joint `StrongBSDCurves` assembly for `11a1`, `17a1`, and `19a1`. Constructing `heegnerBaseOne11` would take `bridge11` (`ModularBridge 11`), `fricke11`, and the existing `Level11.lean` / `Level11Neg8.lean` CM evaluation, then pass directly into `ringClassHeegnerPointsOfBaseAway`.

### Headline Lean statements

```lean
-- TauTrack.HeegnerBridge.BaseOne (HeckeOrbitOne.lean, SystemOne.lean, QuadTwist.lean)
structure HeegnerBaseOne {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (B : ModularBridge N W) {ε : ℤ} (F : B.FrickeRelation ε)
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2)
noncomputable def ringClassHeegnerPointsOfBaseAway ... :
    RingClassHeegnerPoints hK base.hdiscr σ₀ W p B₁ hgood ε base.yK
noncomputable def ringClassHeegnerPointsOfBase ... :
    RingClassHeegnerPoints hK base.hdiscr σ₀ W p (baseOneBadPrimes B₀ N K B) ... ε base.yK

-- TauTrack.HeegnerBridge.Instances (HeegnerBase19.lean, HeegnerBase17.lean, Saturation19.lean, Saturation17.lean)
def yK19 : (Level19.E19Q.baseChange Kneg2).toAffine.Point
def yK17 : (Level17.E17Q.baseChange Kneg2).toAffine.Point
noncomputable def heegnerBaseOne19 : HeegnerBaseOne bridge19 fricke19 Kneg2 finrank_Kneg2
noncomputable def heegnerBaseOne17 : HeegnerBaseOne bridge17 fricke17 Kneg2 finrank_Kneg2
noncomputable def ringClassHeegnerPoints19Base (σ₀ : Kneg2 →ₐ[ℚ] SeparableClosure ℚ) (p : ℕ)
    [Fact p.Prime] :
    RingClassHeegnerPoints finrank_Kneg2 hdiscr_Kneg2 σ₀ Level19.E19Q p
      badPrimes19Base hasGoodReductionAt_E19Q_of_not_mem_base (-1) yK19
noncomputable def ringClassHeegnerPoints17Base (σ₀ : Kneg2 →ₐ[ℚ] SeparableClosure ℚ) (p : ℕ)
    [Fact p.Prime] :
    RingClassHeegnerPoints finrank_Kneg2 hdiscr_Kneg2 σ₀ Level17.E17Q p
      badPrimes17Base hasGoodReductionAt_E17Q_of_not_mem_base (-1) yK17
theorem yK19_not_mem_nsmul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (Q : (Level19.E19Q.baseChange Kneg2).toAffine.Point) : p • Q ≠ yK19
theorem yK17_not_mem_nsmul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (Q : (Level17.E17Q.baseChange Kneg2).toAffine.Point) : p • Q ≠ yK17
theorem yK17_not_mem_two_nsmul
    (Q : (Level17.E17Q.baseChange Kneg2).toAffine.Point) : 2 • Q ≠ yK17
theorem yK17_not_mem_prime_nsmul {p : ℕ} (hp : p.Prime)
    (Q : (Level17.E17Q.baseChange Kneg2).toAffine.Point) : p • Q ≠ yK17
```

### Verification

- **Builds** (all under `systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 env LEAN_NUM_THREADS=2 LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152`):
  - `lake build TauTrack.HeegnerBridge.BaseOne.SystemOne` — exit 0, 0 warnings.
  - `lake build TauTrack.HeegnerBridge.Instances.HeegnerBase19` — exit 0, 0 warnings.
  - `lake build TauTrack.HeegnerBridge.Instances.HeegnerBase17` — exit 0, 0 warnings.
  - `lake build TauTrack.HeegnerBridge.Instances.Saturation19` — exit 0, 0 warnings.
  - `lake build TauTrack.HeegnerBridge.Instances.Saturation17` — exit 0, 0 warnings.
- **`#print axioms`** (under the 8 GiB cap): every one of `ringClassHeegnerPointsOfBaseAway`, `ringClassHeegnerPointsOfBase`, `heegnerBaseOne19`, `heegnerBaseOne17`, `ringClassHeegnerPoints19Base`, `ringClassHeegnerPoints17Base`, `yK19_not_mem_nsmul`, `yK17_not_mem_nsmul`, `yK17_not_mem_two_nsmul`, and `yK17_not_mem_prime_nsmul` depends strictly on `[propext, Classical.choice, Quot.sound]`.
- **Forbidden tokens**: `grep -rnE "sorry|native_decide|\baxiom\b|\badmit\b"` across all 10 new Lean files — 0 hits.
- **Numerical script**: `~/Math/.venv/bin/python scripts/numerics/heegner_base_19_17.py` — exit 0, all exact assertions pass and agree with Lean statements.
- **Existing files changed**: none (only `git mv tasks/open/T008-heegner-base-one.md tasks/claimed/T008-heegner-base-one.md` + this report).

### Files and commits

- `8f379b3`: claim T008
- `37dbe59`: `scripts/numerics/heegner_base_19_17.py` (564 lines) + field choice recorded
- `9365603`: Step 1 — `HeckeOrbitOne.lean` (1209), `FrobCongOne.lean` (1050), `SystemOne.lean` (546)
- `e481590`: Steps 2–3 — `SplitNeg2.lean` (636), `BaseOneModularCert.lean` (652), `HeegnerBase19.lean` (790), `HeegnerBase17.lean` (951)
- `da99825`: Step 4 — `QuadTwist.lean` (242), `Saturation19.lean` (447), `Saturation17.lean` (481)
- Report commit appended to `tasks/claimed/T008-heegner-base-one.md`.
