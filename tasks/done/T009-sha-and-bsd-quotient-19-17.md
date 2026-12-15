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

All seven targets of T009 are proved unconditionally in `tau-track/TauTrack/GenusOneBSD/` with zero `sorry`, zero `axiom`, zero `native_decide`, and zero modifications to existing Lean files. The joint assembly file `BSDBridge/StrongBSDCurves.lean` awaits T008's Heegner systems and `(h5)` proofs (the task finishing second writes `BSDBridge/StrongBSDCurves.lean`, per `tasks/ROUND-3.md`).

### Stages completed

1. **Rank 0 and `WeakBSD` (Milestone 1, committed separately at `46d700a`)**:
   - **19a1** (`Cubic76.lean`, `Selmer19a3.lean`, `Velu19.lean`): complete 2-descent on `curve19a3 : y² + y = x³ + x² + x` (`curve19a3Model : y² = x³ + x² + x + 1/4`, cubic `X³ + 2X² + 4X + 2` of discriminant `−76`, Minkowski bound `< 3` forcing unique prime `(θ)` of norm 2 hence `h = 1`, unit rank 1, unit `η = 1 + 2T` excluded over `ℚ₂` modulo 4) gives `#Sel₂(19a3Model) = 1`, `rank 19a3(ℚ) = 0`, and `Ш(19a3)[2] = 0`. Vélu's 3-isogeny `isogeny19 : 19a3 → 19a1` with kernel `{O, (0, 0), (0, −1)}` lands on `E19Q` verbatim (`degree = 3`), yielding `finrank_point_E19Q`, `sha_torsionBy_two_E19Q`, and `weakBSD_curve19a1`.
   - **17a1** (`Selmer17a1.lean`): direct 2-descent on `curve17a1Model : Y² = X³ + 30X² + 289X` (`variableChange17 • E17Q = curve17a1Model`, étale algebra `ℚ × ℚ(i)`) unramified outside `{2, 17}`. The `ℚ₁₇` local condition (embedding `i ↦ −i₁₇` with `i₁₇ ≡ 4 mod 17`, verified across all five branches by Hensel's lemma) leaves `{1, [i], [4 − i], [i(4 − i)]}`, and the `ℚ₂` local condition modulo 16 excludes `[i]`, giving `#Sel₂ ≤ 2`. Together with `(0, 0) ∈ E[2]`, this gives `#Sel₂ = #E[2] = 2`, `finrank_point_E17Q`, `sha_torsionBy_two_E17Q`, and `weakBSD_curve17a1`.
   - Re-exported in `WeakBSD.lean` (`milestone1_19a1_17a1`).
2. **Large Galois image** (`PrimeLevelInvariants.lean` Part A): general prime-level theorem `galRep_surjective_of_prime_power_disc` / `rhoBarSurjective_of_prime_power_disc` instantiated to `galRep_surjective_19a1` / `rhoBarSurjective_19a1` (`p ≠ 2, 3`) and `galRep_surjective_17a1` / `rhoBarSurjective_17a1` (`p ≠ 2`).
3. **Local condition `(h3)`** (`PrimeLevelInvariants.lean` Part C): general `localCondition_of_split_Ik` (for any quadratic Galois `K` in which `N` splits) and `localCondition_ne_N_of_prime_power_disc` (for `p = N`), instantiated to `localCondition_E19Q` (`p ≠ 2, 3, 19`), `localCondition_E19Q_at_19`, `localCondition_E17Q` (`p ≠ 2, 17`), and `localCondition_E17Q_at_17`.
4. **`Ш[N] = 0` local vanishing** (`PrimeLevelInvariants.lean` Part D): general `descentClassesVanishAt_of_splitNode` over any quadratic number field `K` (when `N > 4` is prime, `2k < min 12 N`, and an integer split-node witness `(x₀, y₀, α)` exists), instantiated to `descentClassesVanishAt_E19Q` (`(5, 9, 4)`), `descentClassesVanishAt_E17Q` (`(7, 13, 12)`), and `descentClassesVanishAt_curve11a2_via_splitNode` (`(5, 5, 5)`).
5. **Small primes**: `sha_torsionBy_two_E19Q` (`Velu19.lean`), `sha_torsionBy_two_E17Q` (`Selmer17a1.lean`), and `sha_torsionBy_three_E19Q` (`ShaThree19Local.lean`, `ShaThree19Kummer.lean`, `ShaThree19Selmer.lean`, `ShaThree19.lean`, via 3-isogeny descent on `isogeny19 : 19a3 → 19a1`, Kummer ratios `3` at 19 and `1` at 3, `3⁶ ≡ 7 ≢ 1 (mod 19)`, `Sel_φ̂ = 0`, `#Sel_φ̂^{3,19} = 9`, `Sel_{φ,{3,19}} = 0`, and Greenberg–Wiles giving `#Sel_φ ≤ 3` and `#Sel₃(19a1) = 3 · #Ш[3] ≤ 3`).
6. **BSD quotient and `L(E, 1) / Ω`**:
   - Torsion orders (`PrimeLevelInvariants.lean` Part B): `card_torsion_E19Q = 3` (via `#(19a1/𝔽₅) = 3`), `card_torsion_E17Q = 4` (via `#(17a1/𝔽₃) = 4`), plus `card_point_E19Q = 3` (`ShaThree19.lean`).
   - Tamagawa numbers (`PrimeLevelInvariants.lean` Part B): general `tamagawaProduct_of_split_Ik`, yielding `tamagawaProduct_E19Q = 3`, `tamagawaNumberAt_19_curve19a3 = 1`, `tamagawaProduct_E17Q = 4`.
   - Central `L`-value (`CentralValuePeriod.lean`): proved in general for any `GenusOneCurve D P WZ` with `HalfDiffPositive D` and `FrickeRelation (-1)` directly from `GenusOneBridge.pointC_eq_expCurve` at the Fricke fixed point `i / √N` (no `ManinLattice` construction needed): `L_cusp_one_eq_two_mul_eich`, `expCurve_L_cusp_one`, `exists_mul_L_one_eq_mul_minimalRealPeriod`, `L_cusp_one_eq_minimalRealPeriod_div_of_lt`. Crude explicit bounds `Ω(19a1) > 99/100`, `Ω(17a1) > 12/10`, and `L(f, 1).re < 6/10` pin `k = 1`, giving `continuation_E19Q_one_eq_period_div_three` (`F 1 = Ω / 3`) and `continuation_E17Q_one_eq_period_div_four` (`F 1 = Ω / 4`).
   - BSD quotient & equivalence (`CentralValuePeriod.lean` Part 3): general `bsdQuotient_of_rank_zero` and `birchSwinnertonDyer_iff_of_rank_zero`, instantiated to `bsdQuotient_E19Q`, `birchSwinnertonDyer_E19Q_iff`, `bsdQuotient_E17Q`, and `birchSwinnertonDyer_E17Q_iff`.
7. **General forms**: steps 2, 3, 4, 6b, 6c, and 6d are all proved as general prime-level / rank-0 theorems (`galRep_surjective_of_prime_power_disc`, `rhoBarSurjective_of_prime_power_disc`, `tamagawaProduct_of_split_Ik`, `localCondition_of_split_Ik`, `descentClassesVanishAt_of_splitNode`, `L_cusp_one_eq_minimalRealPeriod_div_of_lt`, `birchSwinnertonDyer_iff_of_rank_zero`). The two curve-specific descent steps (2-descent over `ℚ(β)` / `ℚ × ℚ(i)` and the `p`-isogeny Greenberg–Wiles descent at `p = 3`) are instantiated directly for `19a1` and `17a1`; a general `p`-isogeny descent theorem would take a prime-degree Vélu isogeny `φ : E' → E` with `c_N(E) = p`, `c_N(E') = 1`, `c_p = 1`, `E'[φ] ≅ ℤ/p`, and `p` not a `p`-th power mod `N`.

### Headline Lean statements

```lean
-- TauTrack.GenusOneBSD (WeakBSD.lean / Velu19.lean / Selmer17a1.lean)
theorem finrank_point_E19Q : Module.finrank ℤ Level19.E19Q.toAffine.Point = 0
theorem finrank_point_E17Q : Module.finrank ℤ Level17.E17Q.toAffine.Point = 0
theorem weakBSD_curve19a1 : BSDBridge.FormalConjectures.WeakBSD Level19.E19Q.toAffine
theorem weakBSD_curve17a1 : BSDBridge.FormalConjectures.WeakBSD Level17.E17Q.toAffine
theorem sha_torsionBy_two_E19Q : AddSubgroup.torsionBy Level19.E19Q.sha 2 = ⊥
theorem sha_torsionBy_two_E17Q : AddSubgroup.torsionBy Level17.E17Q.sha 2 = ⊥

-- TauTrack.GenusOneBSD (PrimeLevelInvariants.lean)
theorem galRep_surjective_of_prime_power_disc (W : WeierstrassCurve ℤ) {N k : ℕ}
    [hN : Fact N.Prime] (hN2 : N ≠ 2) (hΔ : W.Δ = -(N : ℤ) ^ k) (hcop : IsCoprime W.c₄ W.Δ)
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hpk : ¬ p ∣ k)
    (ha2 : ((W.baseChange (ZMod 2)).frobeniusTrace : ZMod p) ≠ 3) :
    Function.Surjective (LargeImage.galRep (W.baseChange ℚ) p)
theorem rhoBarSurjective_of_prime_power_disc ... : Kolyvagin.RhoBarSurjective (W.baseChange ℚ) p
theorem galRep_surjective_19a1 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    Function.Surjective (LargeImage.galRep Level19.E19Q p)
theorem rhoBarSurjective_19a1 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    Kolyvagin.RhoBarSurjective Level19.E19Q p
theorem galRep_surjective_17a1 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Function.Surjective (LargeImage.galRep Level17.E17Q p)
theorem rhoBarSurjective_17a1 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Kolyvagin.RhoBarSurjective Level17.E17Q p
theorem localCondition_of_split_Ik ...
theorem localCondition_E19Q {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (hK : Module.finrank ℚ K = 2) (hjac : jacobiSym (NumberField.discr K) 19 = 1)
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp19 : p ≠ 19) : ...
theorem localCondition_E17Q {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (hK : Module.finrank ℚ K = 2) (hjac : jacobiSym (NumberField.discr K) 17 = 1)
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp17 : p ≠ 17) : ...
theorem descentClassesVanishAt_of_splitNode ...
theorem descentClassesVanishAt_E19Q ...
theorem descentClassesVanishAt_E17Q ...
theorem descentClassesVanishAt_curve11a2_via_splitNode ...
theorem card_torsion_E19Q : Nat.card (AddCommGroup.torsion Level19.E19Q.toAffine.Point) = 3
theorem card_torsion_E17Q : Nat.card (AddCommGroup.torsion Level17.E17Q.toAffine.Point) = 4
theorem tamagawaProduct_of_split_Ik ...
theorem tamagawaProduct_E19Q : Level19.E19Q.tamagawaProduct (R := ℤ) = 3
theorem tamagawaProduct_E17Q : Level17.E17Q.tamagawaProduct (R := ℤ) = 4

-- TauTrack.GenusOneBSD (ShaThree19.lean)
theorem sha_torsionBy_three_E19Q : AddSubgroup.torsionBy Level19.E19Q.sha 3 = ⊥

-- TauTrack.GenusOneBSD (CentralValuePeriod.lean)
theorem L_cusp_one_eq_minimalRealPeriod_div_of_lt ...
theorem continuation_E19Q_one_eq_period_div_three ⦃F U⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ Level19.E19Q.LFunction) F U) (h1 : (1 : ℂ) ∈ U) :
    F 1 = ((Level19.E19Q.minimalRealPeriod / 3 : ℝ) : ℂ)
theorem continuation_E17Q_one_eq_period_div_four ⦃F U⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ Level17.E17Q.LFunction) F U) (h1 : (1 : ℂ) ∈ U) :
    F 1 = ((Level17.E17Q.minimalRealPeriod / 4 : ℝ) : ℂ)
theorem bsdQuotient_E19Q :
    Level19.E19Q.bsdQuotient = Level19.E19Q.minimalRealPeriod * Nat.card Level19.E19Q.sha / 3
theorem bsdQuotient_E17Q :
    Level17.E17Q.bsdQuotient = Level17.E17Q.minimalRealPeriod * Nat.card Level17.E17Q.sha / 4
theorem birchSwinnertonDyer_iff_of_rank_zero ...
theorem birchSwinnertonDyer_E19Q_iff :
    Level19.E19Q.BirchSwinnertonDyer ↔ (Finite Level19.E19Q.sha → Nat.card Level19.E19Q.sha = 1)
theorem birchSwinnertonDyer_E17Q_iff :
    Level17.E17Q.BirchSwinnertonDyer ↔ (Finite Level17.E17Q.sha → Nat.card Level17.E17Q.sha = 1)
```

### Verification

- **Builds** (all under `systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 env LEAN_NUM_THREADS=2 LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152`):
  - `lake build TauTrack.GenusOneBSD.WeakBSD` — exit 0, 0 warnings.
  - `lake build TauTrack.GenusOneBSD.PrimeLevelInvariants` — exit 0, 0 warnings.
  - `lake build TauTrack.GenusOneBSD.CentralValuePeriod` — exit 0, 0 warnings.
  - `lake build TauTrack.GenusOneBSD.ShaThree19` — exit 0, 0 warnings.
- **`#print axioms`** (under the 8 GiB cap): every one of the 35 headline declarations listed above depends strictly on `[propext, Classical.choice, Quot.sound]`.
- **Forbidden tokens**: `grep -rnE "sorry|native_decide|\baxiom\b|\badmit\b" tau-track/TauTrack/GenusOneBSD/` — 0 hits.
- **Numerical script**: `~/Math/.venv/bin/python scripts/numerics/bsd_quotient_19_17.py` — exit 0 (`L(19a1, 1)/Ω ≈ 0.3333333333333333333333333`, `L(17a1, 1)/Ω ≈ 0.25`, all exact assertions passed).
- **Existing files changed**: none (only `git mv tasks/open/T009-sha-and-bsd-quotient-19-17.md tasks/claimed/T009-sha-and-bsd-quotient-19-17.md` + this report).

### Files and commits

- `e7c3921`: claim T009
- `eec1465`: `scripts/numerics/bsd_quotient_19_17.py` (278 lines)
- `46d700a`: Milestone 1 — `Cubic76.lean` (180), `Selmer19a3.lean` (891), `Velu19.lean` (270), `Selmer17a1.lean` (2212), `WeakBSD.lean` (68)
- `c08464a`: Steps 2–4, 6–7 — `PrimeLevelInvariants.lean` (958), `CentralValuePeriod.lean` (888)
- `a53a3d8`: Step 5 — `ShaThree19Local.lean` (462), `ShaThree19Kummer.lean` (269), `ShaThree19Selmer.lean` (704), `ShaThree19.lean` (151)
- Report commit appended to `tasks/claimed/T009-sha-and-bsd-quotient-19-17.md`.
