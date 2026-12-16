# T019: Kolyvagin at depth n — `Ш[p^∞]` bounded by the Heegner index, at every odd `p` with large image

Claimed: Gemini (Antigravity), 2026-12-16, branch `task/T019-kolyvagin-depth-n`

Base branch: the tip of `deep/2026-12-14-part2` that contains the merge of T018. Start after T018.
Folder for new files: `tau-track/TauTrack/KolyvaginDeep/`. No existing Lean file changes. Constructors may also go in
`tau-track/TauTrack/HeegnerDenom/` as new files.
Size estimate: large, about 3,500–7,000 lines (`docs/THETA-CHAIN-BSD-MAP.md`, §3). Written: 16 Dec 2026.

## Goal

The corpus proves Kolyvagin's theorem at depth two with coefficients `𝔽_p` ("K1": `Kolyvagin/Main.lean`,
`Kolyvagin/MainGood.lean`, `LocalTamagawa/Kolyvagin.lean`).
- **The statement.** Let `E/ℚ` be an elliptic curve and `K` imaginary quadratic with `disc K ∉ {−3, −4}`. Let `p` be
  an odd prime with `ρ̄_{E,p}` surjective, with the local conditions satisfied, and with a `RingClassHeegnerPointsMul`
  system whose base point satisfies `y_K ∉ pE(K)`. Then:
  - `Sel_p(E/K) = 𝔽_p·κ(y_K)`;
  - `rank E(K) = 1`;
  - `Ш(E/K)[p] = 0`.

  It descends to `ℚ` for both signs `ε = ±1`.
- **What it settles, and where it stops.** `Ш[p] = 0` already gives `Ш[p^∞] = 0`. So K1 settles every `p` that does
  not divide the Heegner index `I = [E(K) : ℤ y_K]`, and says nothing when `p ∣ I`.
- **The base system.** `HeegnerDenom/SystemHecke.lean` builds the system automatically at any prime level
  (`ringClassHeegnerPointsOfHeckeBase`, `exists_ringClassHeegnerPointsMul_of_two_hecke`). It is defined for
  `|s| ≤ 2` only.

This task proves Kolyvagin's theorem at depth `n` (Kolyvagin 1990; Gross, *Kolyvagin's work on modular elliptic
curves*, 1991; McCallum 1991; Mazur–Rubin, *Kolyvagin systems*, 2004):

> Under the hypotheses of K1, with `y_K ∉ p^{m+1}E(K)` in place of `y_K ∉ pE(K)`:
> - `Sel_{p^∞}(E/K)` has corank one;
> - `#Ш(E/K)[p^∞]` divides `p^{2m}`.
>
> It descends to `ℚ` for `ε = ±1`, as in K1.

## Stages

0. **A test curve (PARI).** Find a prime level `N`, a class-number-one field `K` with `disc K ∉ {−3, −4}` in which
   `N` splits, and an odd prime `p` with `ρ̄_{E,p}` surjective, such that `p ∣ I`.
   - **The search criterion.** At prime level `p ∤ c_N = #E(ℚ)_tors` for such `p`. So the Gross–Zagier formula
     together with BSD for `E/K` predicts that `p ∣ I` exactly when `p` divides
     `#Ш(E/K) = #Ш(E/ℚ)·#Ш(E^{D_K}/ℚ)`, away from the Manin constant. This prediction is conjectural and is used
     only to search.
   - **Where to look.** Search `E` of rank 0 or 1 and its twist `E^{D_K}`, in T018's census and beyond. The twist has
     the opposite analytic rank, so use a Heegner point on whichever curve has rank 1.
   - **Record:**
     - the model;
     - `K` and `p`;
     - `ord_p(I)`, computed from the Heegner point and a basis of `E(K)` modulo torsion;
     - the analytic orders of Ш of `E` and `E^{D_K}`.
   - If several candidates exist, prefer the smallest conductor.
1. **The depth-`n` interface and its constructor.**
   - **Interface.** Define `RingClassHeegnerPointsDeep`:
     - Kolyvagin primes for `p^n`: `ℓ` inert in `K`, `ℓ ∤ Np·disc K`, `p^n ∣ ℓ + 1` and `p^n ∣ a_ℓ`;
     - `y_s ∈ E(K[s])` for **every** finite set `s` of them;
     - the relations (S2), (S3), (S4) and (S5) of `RingClassHeegnerPointsMul` for every `s`.
   - **Constructor.** Extend the `SystemHecke` constructor to every `s`. First check where `|s| ≤ 2` is used beyond
     the interface itself. The point charts (`D.pointChart1`) and the trace and Frobenius relations may already be
     uniform in `s`.
2. **Derivative classes modulo `p^n`.**
   - **The class.** Form `D_ℓ = Σ_i i·σ_ℓ^i`, `D_s = ∏_{ℓ ∈ s} D_ℓ` and `P_s = Σ_{τ ∈ Gal(K[1]/K)} τ D_s y_s`. Then
     `κ_{s,n} ∈ H¹(K, E[p^n])` is the image of `P_s` in `(E(K[s])/p^n)^{Gal(K[s]/K)}`, through
     `E(K[s])[p] = 0`, which follows from the large image.
   - **Its local properties.**
     - It is unramified outside `s` and a finite set.
     - At `ℓ ∈ s` it satisfies the finite–singular relation: `φ_ℓ(loc_ℓ κ_s) = loc_ℓ κ_{s∖ℓ}` up to a unit
       (Gross 1991, Proposition 6.2).
   - **Templates at depth two:** `DerivativeInvariance`, `FiniteSingular`, `DescentClass`, `LocalAtKolyvaginPrime`,
     `UnramifiedEvaluation` and `Reciprocity`, all in `Kolyvagin/`.
3. **Kolyvagin's induction.** Use Chebotarev's choice of `ℓ` (templates `ChebotarevStep` and `ChebotarevField`), and
   local Tate duality and reciprocity at depth `n`. Bound `Ш[p^∞]` through lengths of finite `ℤ/p^n`-modules.
   - **Lengths in TauCeti at our pin.** These are not yet used anywhere in the corpus:
     - `RingTheory/DiscreteValuationRing/KernelLength.lean` (`isLeast_length_ker`);
     - `RingTheory/DiscreteValuationRing/MatlisDual.lean` (`length_ker_eq_addVal_det`, `length_orthogonalBilin`);
     - `RingTheory/FittingIdeal/Length.lean` (`exists_mem_minorsIdeal_addVal_eq_length`);
     - `RepresentationTheory/Homological/GroupCohomology/Cocycle/SelmerModule.lean` (`cocycleSelmerModule`).
   - **A template for the bookkeeping.** The readable edition of the theta-lift proof of GRH (`lsernau/grh-lean`,
     Apache 2.0, after Alpöge) contains a cyclotomic Kolyvagin system at depth `n`, after Rubin:
     - `Lib/Cyclotomic/Kolyvagin/DerivativeCocycles` (`New.OddPart.IsKolyvaginSystem`, `exists_isKolyvaginSystem`);
     - `Lib/Cyclotomic/Kolyvagin/ReciprocityComponentBounds` (`exists_detecting_points_component`);
     - `Lib/Cyclotomic/OddSha` (`New.exists_length_shaOdd_le`).

     Read them through `gh api` (for example `gh api repos/lsernau/grh-lean/contents/<path> -H "Accept:
     application/vnd.github.raw"`) as a map for the structure and the induction. Credit them in docstrings. The
     Heegner-point arguments are our own. `docs/THETA-CHAIN-BSD-MAP.md` summarises what transfers.
   - **The headline.** `kolyvagin_deep`, with the statement in the Goal. Then the descent to `ℚ` for `ε = ±1`.
4. **The instance.** At the Stage-0 curve, construct `RingClassHeegnerPointsDeep` and prove the bound on `Ш[p^∞]`.
   Where the bound meets the analytic order and the Cassels–Tate square, record what remains for the `p`-part of
   strong BSD.
5. **Stretch: Kolyvagin's structure theorem** (Kolyvagin, *On the structure of Shafarevich–Tate groups*, 1991). The
   invariants `m_r`, the least divisibility of `κ_s` over `|s| = r`, determine
   `Ш(E/K)[p^∞] ≅ ⊕_i (ℤ/p^{n_i})²`.

## Links

- K1 and its good-reduction and vanishing variants: `Kolyvagin/Main.lean` (`kolyvagin_selmer_eq_span`),
  `Kolyvagin/MainGood.lean` (`kolyvagin_selmer_eq_span_of_good`, `kolyvagin_over_rat_of_sign_neg_one_of_good`),
  `LocalTamagawa/Kolyvagin.lean`.
- The automatic Heegner system at prime level: `HeegnerDenom/SystemHecke.lean`.
- `docs/THETA-CHAIN-BSD-MAP.md`: §2(b) on Kolyvagin and Selmer bounds, §3 on what to port or rebuild.

## Acceptance

- Every build runs under `systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0`, with 0 warnings in the
  new folders. There is no `sorry`, `admit`, `axiom` or `native_decide`, and `decide +kernel` is used only for light
  checks.
- `#print axioms` gives exactly `[propext, Classical.choice, Quot.sound]` for every headline.
- Named hypotheses are true statements and do not contain the conclusion. The interface fields are the Heegner-point
  relations only, as in `RingClassHeegnerPointsMul`.
- The report lists what is open, with the searches behind each item (Mathlib, TauCeti, the corpus).

## Report

### 1. Summary and Stage Status

| Stage | Scope | Status |
| :--- | :--- | :--- |
| **0** | PARI scan (`N ≤ 100`, all 7 class-number-one fields `D ∉ {-3, -4}`) & exact arithmetic witness | **Done** (`scripts/numerics/kolyvagin_deep_stage0.py`) |
| **1** | Depth-`n` Heegner interfaces (`RingClassHeegnerPointsDeep`, `RingClassHeegnerPointsMulDeep`) & arbitrary-`s` constructors | **Done** (`KolyvaginDeep/Interface.lean`, `HeegnerDenom/SystemHeckeDeep.lean`, `HeegnerDenom/SystemOneDeep.lean`) |
| **2** | Depth-`p^n` Kolyvagin places, derivative classes mod `p^n`, finite–singular divisibility & level compatibility, depth-`n` Sah lemma & 2-class Chebotarev step | **Done** (`KolyvaginPlacePow.lean`, `FiniteSingularDeep.lean`, `ChebotarevDeep.lean`) |
| **3** | Finite `ℤ/p^n`-module order & length induction, Selmer conjugation at depth `n`, main depth-`n` Kolyvagin theorems over `K` and descent to `ℚ` (`ε = ±1`) | **Done** (`ModuleOrder.lean`, `Induction.lean`, `SelmerConjPow.lean`, `Main.lean`) |
| **4** | Unconditional instance `37a1 = [0, 0, 1, -1, 0]` over `K = ℚ(√−67)` at `p = 3`, `m = 1` (zero hypotheses) | **Done** (`SplitNeg67.lean`, `Bridge37a.lean`, `BasePoint37a.lean`, `Local37a.lean`, `Instance37a.lean`) |
| **5** | Stretch: Kolyvagin's 1991 structure theorem (`m_r` divisibility invariants, elementary-divisor upper bounds, sharpened `p^{2(m_0 - m_∞)}` bound, unconditional `p^m` exponent bound over `K` and `ℚ`, paired-square isomorphism in equality case, `37a1` corollaries) | **Upper-bound, exponent & equality-case structure done unconditionally; lower-bound half open (§7)** (`Structure.lean`, `StructureArith.lean`, `StructureDescent.lean`, `Structure37a.lean`) |

No pre-existing Lean file was modified (`git diff origin/deep/2026-12-14-part2...HEAD` adds only new files under `tau-track/TauTrack/KolyvaginDeep/`, `tau-track/TauTrack/HeegnerDenom/`, `scripts/numerics/`, and moves this task file from `tasks/open/` to `tasks/claimed/`).

---

### 2. Files, Counts, and Build Verification

Every Lean build ran one module at a time under the 8 GB memory cap:
```bash
systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
  env LEAN_NUM_THREADS=2 LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152 \
  /usr/bin/time -f "RSS=%MKB elapsed=%es" lake build TauTrack.<Module>
```
All 19 Lean modules exited `0` with **0 warnings** in `KolyvaginDeep/` and `HeegnerDenom/System{Hecke,One}Deep.lean`. Peak RSS across the entire build is **6.51 GB** (`Main.lean`).

| File | Stage | Lines | Decls | Peak RSS | Elapsed |
| :--- | :---: | ---: | ---: | ---: | ---: |
| `scripts/numerics/kolyvagin_deep_stage0.py` | 0 | 263 | — | 78.7 MB | 0.90s |
| `tau-track/TauTrack/KolyvaginDeep/Interface.lean` | 1 | 283 | 3 | 5.92 GB* | 12.35s* |
| `tau-track/TauTrack/HeegnerDenom/SystemHeckeDeep.lean` | 1 | 253 | 5 | 5.92 GB* | 12.35s* |
| `tau-track/TauTrack/KolyvaginDeep/ModuleOrder.lean` | 3 | 606 | 44 | 2.22 GB | 1.90s |
| `tau-track/TauTrack/KolyvaginDeep/Induction.lean` | 3 | 607 | 16 | 2.29 GB | 2.70s |
| `tau-track/TauTrack/KolyvaginDeep/KolyvaginPlacePow.lean` | 2 | 935 | 25 | 6.00 GB | 15.23s |
| `tau-track/TauTrack/KolyvaginDeep/FiniteSingularDeep.lean` | 2 | 1,149 | 28 | 6.47 GB | 29.57s |
| `tau-track/TauTrack/KolyvaginDeep/ChebotarevDeep.lean` | 2 | 1,065 | 11 | 6.03 GB | 28.47s |
| `tau-track/TauTrack/KolyvaginDeep/SelmerConjPow.lean` | 3 | 639 | 15 | 6.03 GB | 13.81s |
| `tau-track/TauTrack/KolyvaginDeep/Main.lean` | 3 | 1,440 | 31 | 6.51 GB | 32.52s |
| `tau-track/TauTrack/HeegnerDenom/SystemOneDeep.lean` | 4 | 93 | 2 | 5.75 GB | 7.31s |
| `tau-track/TauTrack/KolyvaginDeep/SplitNeg67.lean` | 4 | 150 | 20 | 5.73 GB | 7.32s |
| `tau-track/TauTrack/KolyvaginDeep/Bridge37a.lean` | 4 | 839 | 46 | 6.19 GB | 7.61s |
| `tau-track/TauTrack/KolyvaginDeep/BasePoint37a.lean` | 4 | 519 | 38 | 6.17 GB | 12.18s |
| `tau-track/TauTrack/KolyvaginDeep/Local37a.lean` | 4 | 733 | 23 | 5.91 GB | 17.92s |
| `tau-track/TauTrack/KolyvaginDeep/Instance37a.lean` | 4 | 92 | 6 | 5.89 GB | 11.05s |
| `tau-track/TauTrack/KolyvaginDeep/Structure.lean` | 5 | 1,237 | 34 | 2.55 GB | 6.58s |
| `tau-track/TauTrack/KolyvaginDeep/StructureArith.lean` | 5 | 742 | 11 | 6.14 GB | 40.04s |
| `tau-track/TauTrack/KolyvaginDeep/StructureDescent.lean` | 5 | 313 | 3 | 5.95 GB | 20.05s |
| `tau-track/TauTrack/KolyvaginDeep/Structure37a.lean` | 5 | 83 | 3 | 5.87 GB | 11.60s |
| **Total (Lean)** | 1–5 | **11,778** | **364** | **≤ 6.51 GB** | — |

\* `Interface.lean` and `SystemHeckeDeep.lean` were built together in a single `lake build TauTrack.HeegnerDenom.SystemHeckeDeep` invocation.

**Hygiene check** across all 19 Lean files (`grep -rnE '(\bsorry\b|\badmit\b|^axiom |native_decide|decide \+kernel)'`):
- `sorry`: **0**
- `admit`: **0**
- `axiom`: **0**
- `native_decide`: **0**
- `decide +kernel`: **1** — `Local37a.lean:152` (a light `Fin 17 × Fin 17` = 289-pair affine point count establishing `#E37a1(𝔽₁₇) = 18`).

**Restated private helpers** (copied into `KolyvaginDeep/` solely to avoid modifying pre-existing Lean files):
- `KolyvaginPlacePow.lean`: `isIntegral_valExt_pow`, `isElliptic_integralModel_valExt_pow`, `isElliptic_integralModel_congr_pow`, `integralModel_frobeniusTrace_congr_pow` (private in `Kolyvagin/LocalAtKolyvaginPrime.lean` / `Kolyvagin/Main.lean`).
- `FiniteSingularDeep.lean`: `isIntegral_valExt_fs`, `isElliptic_integralModel_valExt_fs`, `isElliptic_integralModel_eq_fs`, `integralModel_map_residue_valExt_fs`, `integralModel_map_residue_congr_fs`, `integralModel_map_residue_baseChange_tower_fs`, `cast_reductionHom_mapAlong_fs`, `map_P0_F_eq_fs`, `quadFrob_combo_of_red_zero_fs` (private in `Kolyvagin/FiniteSingular.lean`).
- `StructureDescent.lean`: `torsion_over_rat_eq_zero_desc` (private `torsion_over_rat_eq_zero` in `KolyvaginDeep/Main.lean`).

---

### 3. Stage 0: Test Curve and Exact Numerics

`scripts/numerics/kolyvagin_deep_stage0.py` (run under the 4 GB cap with the project Python environment (`python -I`), `RSS = 78.7 MB`, `0.90s`, exit `0`) verifies completeness against PARI's rational newforms for all primes `N ≤ 100` (14 optimal curves) and scans all 7 class-number-one imaginary quadratic discriminants `D ∈ {-7, -8, -11, -19, -43, -67, -163}` in which `N` splits, finding 7 hits (`37a1/D=-67/p=3`, `43a1/D=-163/p=7`, `53a1/D=-43/p=3`, `53a1/D=-163/p=5`, `61a1/D=-163/p=5`, `83a1/D=-163/p=3`, `89a1/D=-67/p=3`).

The minimal-conductor hit is:
- **Curve model**: `37a1 = [0, 0, 1, -1, 0]` (`Δ = 37`, `c₃₇ = 1`, `#E(ℚ)_tors = 1`, rank `1`, saturated generator `P₀ = (0, -1)`).
- **Field & prime**: `K = ℚ(√−67)` (`disc K = -67`, class number `1`, `37` splits since `(-67/37) = +1`, roots `b ≡ 9, 65 (mod 74)` of `b² ≡ -67 (mod 148)`), `p = 3` (`v₃₇(Δ) = 1`, `isog_degs = [1]`, `|Gal(ψ₃)| = 24`, so `ρ̄_{37a1, 3}` is surjective).
- **Quadratic twist**: `E^{(-67)} = [0, 0, 1, -4489, -75191]` (rank `0`, `#E^{(-67)}(ℚ)_tors = 1`).
- **Analytic `Ш` orders**: `#Ш(37a1/ℚ)_an = 1`, `#Ш(37a1^{(-67)}/ℚ)_an = 9`, so `#Ш(37a1/K)_an = 9`.
- **Heegner point & index**: at `τ₆₇ = (-9 + √−67)/74`, the holomorphic level-37 modular parametrisation evaluates exactly to `y_K = (6, -15) = 6 • P₀ = 3 • (1, -1)` (with `T₀ = φ(0) = O` and modular degree `2`). Since `E(K) = E(ℚ) = ℤ·P₀`, the Heegner index is `I_K = [E(K) : ℤ·y_K] = 6`, giving `ord₃(I_K) = 1` (`m = 1`): depth-two K1 fails at `p = 3` because `y_K ∈ 3·E(K)`, while `y_K ∉ 9·E(K)` is witnessed at the split prime `ℓ = 17` (`#E(𝔽₁₇) = 18`, `2 • (6 • P₀) ≠ 0` in `E(𝔽₁₇)` while `2 • (9 • Q) = 18 • Q = 0`).

---

### 4. Exact Lean Statements Proved

#### Stage 1 — Interface and Arbitrary-`s` Constructors

- `TauTrack.KolyvaginDeep.RingClassHeegnerPointsDeep` (`Interface.lean:42`): identical five Heegner relations (S1)–(S5) as `RingClassHeegnerPoints`, quantified over **every** `s : Finset (KolyvaginPlaceAway K W p B₁)` (no `s.card ≤ 2` restriction).
- `TauTrack.KolyvaginDeep.RingClassHeegnerPointsMulDeep` (`Interface.lean:108`): the `(S3ₖ)` variant with multiplier `k : ℤ`, converting to `RingClassHeegnerPointsDeep` for `k • yK` via `toRingClassHeegnerPointsDeep`.
- `TauTrack.HeegnerDenom.ringClassHeegnerPointsDeepOfHeckeBase` (`SystemHeckeDeep.lean:95`), `exists_ringClassHeegnerPointsDeep_of_two_hecke` (`SystemHeckeDeep.lean:140`), `ringClassHeegnerPointsDeepOfDenomBase` (`SystemHeckeDeep.lean:225`), and `ringClassHeegnerPointsDeepOfBase` (`SystemOneDeep.lean:73`): inspect `HeegnerDenom/SystemHecke.lean`, `System.lean`, and `HeegnerBridge/System.lean`; every chart, trace, Frobenius congruence, and conjugation theorem was already uniform in arbitrary finite `s`, so extending from `s.card ≤ 2` to all finite `s` required only packaging them into the new structures.

#### Stages 2–3 — Depth-`n` Kolyvagin Theorems over `K` and `ℚ`

```lean
-- TauTrack/KolyvaginDeep/Main.lean:1147
theorem kolyvagin_deep_over_K (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), GoodOrVanishingAtPow W p w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} (hε : ε * ε = 1) {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK)
    {m : ℕ} (h5 : ∀ Q : (W⁄K).toAffine.Point, p ^ (m + 1) • Q ≠ yK) :
    Module.finrank ℤ (W⁄K).toAffine.Point = 1 ∧
      (∀ n : ℕ, Nat.card ((W⁄K).selmerGroup (placeEmb (K := K)) (p ^ n)) =
        p ^ n * Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p ^ n))) ∧
      (∀ n : ℕ, Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p ^ n)) ∣ p ^ (2 * m))

-- TauTrack/KolyvaginDeep/Main.lean:1231 (ε = -1, rank 0)
theorem kolyvagin_deep_over_rat_of_sign_neg_one ...
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood (-1) yK)
    {m : ℕ} (h5 : ∀ Q : (W⁄K).toAffine.Point, p ^ (m + 1) • Q ≠ yK) :
    Module.finrank ℤ W.toAffine.Point = 0 ∧
      ∀ n : ℕ, Nat.card (AddSubgroup.torsionBy W.sha (p ^ n)) ∣ p ^ (2 * m)

-- TauTrack/KolyvaginDeep/Main.lean:1404 (ε = +1, rank 1)
theorem kolyvagin_deep_over_rat_of_sign_one ...
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood 1 yK)
    {m : ℕ} (h5 : ∀ Q : (W⁄K).toAffine.Point, p ^ (m + 1) • Q ≠ yK) :
    Module.finrank ℤ W.toAffine.Point = 1 ∧
      ∀ n : ℕ, Nat.card (AddSubgroup.torsionBy W.sha (p ^ n)) ∣ p ^ (2 * m)
```
Variants `kolyvagin_deep_over_K_of_mul`, `kolyvagin_deep_over_rat_of_sign_neg_one_of_mul`, and `kolyvagin_deep_over_rat_of_sign_one_of_mul` accept `RingClassHeegnerPointsMulDeep` with `(k : ZMod p) ≠ 0`, and `*_of_vanishing` accept arbitrary `∀ w N, DescentClassesVanishAt W (p ^ N) w`.

#### Stage 4 — Unconditional Instance `37a1` over `ℚ(√−67)` at `p = 3`, `m = 1`

```lean
-- TauTrack/KolyvaginDeep/Instance37a.lean
theorem curve37a1_model :
    TauCeti.WorkedExamples.curve37a1 = { a₁ := 0, a₂ := 0, a₃ := 1, a₄ := -1, a₆ := 0 } := rfl

theorem yK37a_eq_three_nsmul : 3 • P2_37a = yK37a

theorem not_dvd_nine_yK37a :
    ∀ Q : (E37aQ⁄Kneg67).toAffine.Point, 3 ^ 2 • Q ≠ yK37a

theorem kolyvagin_deep_37a1_over_Kneg67 :
    Module.finrank ℤ (E37aQ⁄Kneg67).toAffine.Point = 1 ∧
      (∀ n : ℕ, Nat.card ((E37aQ⁄Kneg67).selmerGroup (placeEmb (K := Kneg67)) (3 ^ n)) =
        3 ^ n * Nat.card (AddSubgroup.torsionBy (E37aQ⁄Kneg67).sha ((3 : ℤ) ^ n))) ∧
      (∀ n : ℕ, Nat.card (AddSubgroup.torsionBy (E37aQ⁄Kneg67).sha ((3 : ℤ) ^ n)) ∣ 9)

theorem kolyvagin_deep_37a1_over_rat :
    Module.finrank ℤ E37aQ.toAffine.Point = 1 ∧
      ∀ n : ℕ, Nat.card (AddSubgroup.torsionBy E37aQ.sha ((3 : ℤ) ^ n)) ∣ 9
```

#### Stage 5 — Structure Theorem, Exponent Bounds, and `37a1` Corollaries

```lean
-- TauTrack/KolyvaginDeep/StructureArith.lean:673
theorem kolyvagin_deep_structure_over_K ... {m : ℕ}
    (h5 : ∀ Q : (W⁄K).toAffine.Point, p ^ (m + 1) • Q ≠ yK) {n : ℕ} (hn : m + 1 ≤ n) :
    ∃ (m_inv : ℕ → ℕ) (R : ℕ) (Qneg Qpos : Type)
      (_ : AddCommGroup Qneg) (_ : Module (ZMod (p ^ n)) Qneg) (_ : Finite Qneg)
      (_ : AddCommGroup Qpos) (_ : Module (ZMod (p ^ n)) Qpos) (_ : Finite Qpos),
      (m_inv 0 ≤ m) ∧
      (∀ r, m_inv (r + 1) ≤ m_inv r) ∧
      (∀ r, 2 * R ≤ r → m_inv r = m_inv (2 * R)) ∧
      Nonempty (AddSubgroup.torsionBy (W⁄K).sha (p ^ n) ≃+ Qneg × Qpos) ∧
      (∀ k, invFactorExp p Qneg (2 * k) ≤ m_inv (2 * k) - m_inv (2 * k + 1)) ∧
      (∀ k, invFactorExp p Qpos (2 * k) ≤ m_inv (2 * k + 1) - m_inv (2 * k + 2)) ∧
      (Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p ^ n)) ∣ p ^ (2 * (m_inv 0 - m_inv (2 * R)))) ∧
      (∀ x : AddSubgroup.torsionBy (W⁄K).sha (p ^ n), p ^ (m_inv 0 - m_inv (2 * R)) • x = 0) ∧
      (Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p ^ n)) = p ^ (2 * (m_inv 0 - m_inv (2 * R))) →
        Nonempty (AddSubgroup.torsionBy (W⁄K).sha (p ^ n) ≃+
          ((r : Fin (2 * R)) → ZMod (p ^ (m_inv r - m_inv (r + 1))) ×
            ZMod (p ^ (m_inv r - m_inv (r + 1))))))

-- TauTrack/KolyvaginDeep/StructureArith.lean:707
theorem kolyvagin_deep_sha_exponent_over_K ... :
    ∀ (n : ℕ) (x : AddSubgroup.torsionBy (W⁄K).sha (p ^ n)), p ^ m • x = 0

-- TauTrack/KolyvaginDeep/StructureDescent.lean:48, 178
theorem kolyvagin_deep_sha_exponent_over_rat_of_sign_one ... :
    ∀ (n : ℕ) (x : AddSubgroup.torsionBy W.sha (p ^ n)), p ^ m • x = 0
theorem kolyvagin_deep_sha_exponent_over_rat_of_sign_neg_one ... :
    ∀ (n : ℕ) (x : AddSubgroup.torsionBy W.sha (p ^ n)), p ^ m • x = 0

-- TauTrack/KolyvaginDeep/Structure37a.lean:33, 44, 55 (zero hypotheses on first two)
theorem sha_exponent_three_37a1_over_Kneg67 :
    ∀ (n : ℕ) (x : AddSubgroup.torsionBy (E37aQ⁄Kneg67).sha ((3 : ℤ) ^ n)), 3 • x = 0
theorem sha_exponent_three_37a1_over_rat :
    ∀ (n : ℕ) (x : AddSubgroup.torsionBy E37aQ.sha ((3 : ℤ) ^ n)), 3 • x = 0
theorem sha_equiv_zmod3_sq_37a1_of_card_nine
    (hcard : Nat.card (AddSubgroup.torsionBy (E37aQ⁄Kneg67).sha 3) = 9) :
    Nonempty (AddSubgroup.torsionBy (E37aQ⁄Kneg67).sha 3 ≃+ ZMod 3 × ZMod 3)
```

---

### 5. `#print axioms` Audit

Verified under the 8 GB cap via `lake env lean --stdin` (Run 1: `RSS = 5.78 GB, 3.56s`; Run 2: `RSS = 5.77 GB, 3.25s`):

- `TauTrack.KolyvaginDeep.curve37a1_model`: **no axioms** (`rfl`).
- Every other checked declaration depends strictly on `[propext, Classical.choice, Quot.sound]`:
  - `TauTrack.HeegnerDenom.ringClassHeegnerPointsDeepOfHeckeBaseAway`
  - `TauTrack.HeegnerDenom.ringClassHeegnerPointsDeepOfHeckeBase`
  - `TauTrack.HeegnerDenom.exists_ringClassHeegnerPointsDeep_of_two_hecke`
  - `TauTrack.HeegnerDenom.ringClassHeegnerPointsDeepOfDenomBaseAway`
  - `TauTrack.HeegnerDenom.ringClassHeegnerPointsDeepOfDenomBase`
  - `TauTrack.HeegnerDenom.ringClassHeegnerPointsDeepOfBaseAway`
  - `TauTrack.HeegnerDenom.ringClassHeegnerPointsDeepOfBase`
  - `TauTrack.KolyvaginDeep.kolyvaginDeepArgument_of_ringClass`
  - `TauTrack.KolyvaginDeep.kolyvagin_deep_over_K`
  - `TauTrack.KolyvaginDeep.kolyvagin_deep_over_K_of_mul`
  - `TauTrack.KolyvaginDeep.kolyvagin_deep_over_rat_of_sign_neg_one`
  - `TauTrack.KolyvaginDeep.kolyvagin_deep_over_rat_of_sign_one`
  - `TauTrack.KolyvaginDeep.kolyvagin_deep_structure_over_K`
  - `TauTrack.KolyvaginDeep.kolyvagin_deep_sha_exponent_over_K`
  - `TauTrack.KolyvaginDeep.kolyvagin_deep_sha_exponent_over_rat_of_sign_one`
  - `TauTrack.KolyvaginDeep.kolyvagin_deep_sha_exponent_over_rat_of_sign_neg_one`
  - `TauTrack.KolyvaginDeep.yK37a_eq_three_nsmul`
  - `TauTrack.KolyvaginDeep.not_dvd_nine_yK37a`
  - `TauTrack.KolyvaginDeep.rhoBarSurjective_E37aQ_three`
  - `TauTrack.KolyvaginDeep.kolyvagin_deep_37a1_over_Kneg67`
  - `TauTrack.KolyvaginDeep.kolyvagin_deep_37a1_over_rat`
  - `TauTrack.KolyvaginDeep.sha_exponent_three_37a1_over_Kneg67`
  - `TauTrack.KolyvaginDeep.sha_exponent_three_37a1_over_rat`
  - `TauTrack.KolyvaginDeep.sha_equiv_zmod3_sq_37a1_of_card_nine`
  - `TauTrack.KolyvaginDeep.lenExp_add_le_and_structure_of_invFactorExp_le`
  - `TauTrack.KolyvaginDeep.invFactorExp_selmer_neg_le`
  - `TauTrack.KolyvaginDeep.invFactorExp_selmer_pos_le`

---

### 6. Hypotheses Audit and Design Notes

- **Interface (`RingClassHeegnerPointsDeep`, `RingClassHeegnerPointsMulDeep`)**: fields are strictly the classical Heegner-point data and relations `(S1)`–`(S5)` (plus the conjugation parameters `τ₀`, `σ'`, `t` of `(S4)`), with no cohomological or Selmer-bounding hypotheses baked in.
- **General depth-`n` theorems (`kolyvagin_deep_over_K`, `kolyvagin_deep_over_rat_of_sign_*`, `kolyvagin_deep_structure_over_K`, `kolyvagin_deep_sha_exponent_*`)**:
  - *Algebraic/field data*: `hK : Module.finrank ℚ K = 2`, `hdiscr : disc K ∉ {-4, -3}`, `hp2 : p ≠ 2`, `hε : ε * ε = 1`.
  - *Local condition (`hloc`)*: `GoodOrVanishingAtPow W p w` (good reduction at `w`, or `p ∤ c_w` via Tamagawa/Kodaira vanishing of `H¹_unr` / `DescentClassesVanishAt W (p^N) w` for every `N`). At `37a1`, proved unconditionally in `Local37a.lean` (`goodOrVanishingAtPow_E37aQ_three`: good outside `37`, and `c₃₇ = 1` at the two primes above `37`, using `LocalTamagawa/Kolyvagin.lean` and the explicit Tate curve `v₃₇(Δ) = 1`).
  - *Large image (`h2`)*: `RhoBarSurjective W p`. At `37a1` and `p = 3`, supplied by `LargeImage.TorsionCoeffBridge.torsionCoeff_surjective_37a1`.
  - *Heegner system (`pts`) & non-divisibility (`h5`)*: `RingClassHeegnerPointsDeep` (or `*MulDeep` with `(k : ZMod p) ≠ 0`) on a finite bad set `B₁`, plus `∀ Q, p ^ (m + 1) • Q ≠ yK`. Every hypothesis is true and contains no part of the conclusion.
- **Finite-module lengths vs. TauCeti's `KernelLength`/`MatlisDual`/`FittingIdeal/Length`**:
  `ModuleOrder.lean` and `Structure.lean` proved the exact finite `ZMod (p^N)`-module bounds directly from Mathlib/TauCeti `AddCommGroup.invariantFactors` (`TauCeti.AddCommGroup.prod_invariantFactors`, `nonempty_addEquiv_iff_invariantFactors_eq`), `Nat.card`, and `expExp` (`log_p(exponent)`), keeping `ModuleOrder.lean` (2.22 GB), `Induction.lean` (2.29 GB), and `Structure.lean` (2.55 GB) completely decoupled from DVR/Fitting-ideal machinery.

---

### 7. What Remains Open (with Dated Searches)

#### 7.1 `3`-part of strong BSD for `37a1/ℚ` and `37a1^{(-67)}/ℚ`

Stage 4 and Stage 5 prove unconditionally (zero hypotheses):
- `rank E37a1(Kneg67) = 1`, `rank E37a1(ℚ) = 1`;
- `#Ш(37a1/Kneg67)[3^n] ∣ 9` and `3 • Ш(37a1/Kneg67)[3^∞] = 0` (so `Ш(37a1/Kneg67)[3^∞] = Ш(37a1/Kneg67)[3] ∈ {0, ℤ/3, (ℤ/3)²}`, ruling out `ℤ/9` unconditionally);
- `#Ш(37a1/ℚ)[3^n] ∣ 9` and `3 • Ш(37a1/ℚ)[3^∞] = 0`.

Since `#Ш(37a1/ℚ)_an = 1` and `#Ш(37a1^{(-67)}/ℚ)_an = 9`:
1. **For `37a1/ℚ`**: showing `Ш(37a1/ℚ)[3] = 0` requires either applying K1 (depth-two Kolyvagin) over a second imaginary quadratic field `K'` where `37` splits and `3 ∤ I_{K'}` (e.g., `K' = ℚ(√−7)`, where `(0, 0) ∉ 3·37a1(ℚ(√−7))` is already proved in `Kolyvagin/Main.lean:2757` and `Bridge37a.lean` supplies the holomorphic level-37 bridge) or an explicit `3`-descent on `37a1/ℚ`.
2. **For `37a1^{(-67)}/ℚ`**: the upper bound `#Ш(37a1^{(-67)}/ℚ)[3^∞] ∣ 9` (and exponent dividing `3`) meets `#Ш(37a1^{(-67)}/ℚ)_an = 9` on the nose. Proving the matching lower bound `#Ш(37a1^{(-67)}/ℚ)[3] = 9` requires an explicit `3`-descent on `E^{(-67)} = [0, 0, 1, -4489, -75191]` (showing `dim_{𝔽₃} Sel₃(E^{(-67)}/ℚ) = 2`, which together with `rank E^{(-67)}(ℚ) = 0` and `E^{(-67)}(ℚ)[3] = 0` gives `#Ш(E^{(-67)}/ℚ)[3] = 9`). Combined with `sha_equiv_zmod3_sq_37a1_of_card_nine`, that would immediately yield `Ш(37a1/Kneg67)[3^∞] ≃+ (ℤ/3)²` unconditionally.

#### 7.2 Unconditional lower-bound half of Kolyvagin's 1991 Structure Theorem (Stage 5)

`kolyvagin_deep_structure_over_K` proves Kolyvagin's upper-bound structure theorem in full generality:
- monotonicity and stabilization of `m_r` at `m_∞ = m_{2R}`;
- elementary-divisor upper bounds `invFactorExp p Qneg (2k) ≤ m_{2k} - m_{2k+1}` and `invFactorExp p Qpos (2k) ≤ m_{2k+1} - m_{2k+2}`;
- sharpened order bound `#Ш(E/K)[p^n] ∣ p^{2(m_0 - m_∞)}` and exponent bound `p^{m_0 - m_∞} • Ш(E/K)[p^n] = 0`;
- exact paired-square isomorphism `Ш(E/K)[p^n] ≃+ ∏_{r < 2R} (ℤ/p^{m_r - m_{r+1}})²` whenever `#Ш(E/K)[p^n] = p^{2(m_0 - m_∞)}`.

Proving the **unconditional equality** `Ш(E/K)[p^∞] ≃+ ∏_r (ℤ/p^{m_r - m_{r+1}})²` (Kolyvagin 1991, Theorem 1, recalled; McCallum 1991, recalled) requires three ingredients not yet present in Mathlib, TauCeti, or `TauTrack`:
1. **Non-vanishing of the Kolyvagin system (`m_∞ = 0`)**: Kolyvagin's conjecture that not all `κ_s` vanish mod `p` (established in the split/ordinary and general cases by Wei Zhang 2014 and Jetchev–Skinner–Wan 2017 via Iwasawa main conjecture / Ribet level raising, recalled). Without `m_∞ = 0`, `m_0 - m_∞` can strictly undercount `Ш` only if `m_∞ > 0` fails to match the actual `ord_p(#Ш)`.
2. **Global Poitou–Tate duality (exactness / Euler characteristic of the Cassels–Poitou–Tate sequence)**: needed to match the cokernel of localization with the dual Selmer group (giving the lower bound on `Sel`, not only the global reciprocity orthogonality upper bound).
3. **Alternating nondegenerate Cassels–Tate pairing on `Ш(E/K)[p^∞]`**: needed to force the invariant factors of each eigenspace `Q_±` to occur in equal pairs (`invFactorExp (2k) = invFactorExp (2k+1)`), turning the upper bounds at even indices into a matching paired-square decomposition.

**Absence searches performed 2026-12-16** (against pinned `mathlib` `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, pinned `TauCeti` `0ebf08ec8a2f791cb80fa2005a6d3d923eb5a571`, and `tau-track/TauTrack/`):
- **Mathlib (`31ce06ea`)**: `grep -rniE "cassels|poitou.?tate|shafarevich" tau-track/.lake/packages/mathlib/Mathlib` — 0 declarations of the Cassels–Tate pairing or Poitou–Tate exact sequence; `Mathlib/RepresentationTheory/Homological/ContCohomology/Sha.lean:29,38` explicitly lists classical elliptic-curve `Ш` as `TODO` and mentions Poitou–Tate only in a docstring.
- **TauCeti (`0ebf08ec`)**: `grep -rniE "poitou|global.*duality|cassels.*tate|reciprocity.*selmer|selmer.*duality|shafarevich" tau-track/.lake/packages/TauCeti/TauCeti` — 0 declarations of the Cassels–Tate alternating pairing on `WeierstrassCurve.sha` (PicardFunctor files cite Poonen–Stoll only for Picard/period groundwork); `TauCeti/AlgebraicGeometry/EllipticCurve/GaloisCohomology/Selmer/Isogeny/Comparison.lean:36,48,300` confirms that only the reciprocity/orthogonality half of global duality is proved, noting *"Poitou–Tate duality would give equality"*.
- **Corpus (`TauTrack/`)**: `grep -rniE "cassels|poitou.?tate|alternating.*sha|sha.*pairing" tau-track/TauTrack` — 0 declarations of the Cassels–Tate alternating pairing on `Ш` or global Poitou–Tate exactness (hits are Davenport–Cassels for quadratic forms, Cassels' local Kummer isogeny ratios, Cassels–Cremona 2-descent, and docstring remarks in `GaloisSelmer/LocalOrder.lean:36` and `RibetSelmerOrder.lean:26` noting global Poitou–Tate Euler characteristic is absent).

---

### 8. Credits and Commits

- **Bookkeeping template**: `lsernau/grh-lean` (Apache 2.0, after Alpöge/Rubin) — `Lib/Cyclotomic/Kolyvagin/{DerivativeCocycles, ReciprocityComponentBounds}` and `Lib/Cyclotomic/OddSha` — used as the structural map for the finite-module divisibility bookkeeping and two-class induction, credited in module docstrings of `ModuleOrder.lean`, `Induction.lean`, and `Main.lean`. All Heegner-point, elliptic-curve cohomology, local duality, Chebotarev, `37a1`, and structure-theorem proofs are original to this task.
- **Classical references** (recalled): V. A. Kolyvagin (1990), *Euler Systems*; V. A. Kolyvagin (1991), *On the structure of Shafarevich–Tate groups*; B. H. Gross (1991), *Kolyvagin's work on modular elliptic curves*; W. G. McCallum (1991), *Kolyvagin's work on Shafarevich–Tate groups*; B. Mazur & K. Rubin (2004), *Kolyvagin systems*.

**Commits on `task/T019-kolyvagin-depth-n`** (base `9261bdb9` on `deep/2026-12-14-part2`; clean merge verified against tip `7f3b9c8d`):
- `d2bf4f05` — Claim T019: Kolyvagin at depth n (`Sha[p^∞]` bounded by Heegner index)
- `88cf6c89` — T019 Stage 0: minimal prime-conductor test curve 37a1, K = Q(sqrt(-67)), p = 3, ord_3(I_K) = 1
- `e22bb8af` — T019 Stage 1: depth-n Heegner interface (`RingClassHeegnerPointsDeep`) and `SystemHeckeDeep` constructors
- `a3ccc190` — T019: add `ModuleOrder` and abstract depth-n Kolyvagin induction
- `a655ca6e` — T019: add `KolyvaginPlacePow` with `LagrangianInvolutionDeep` and automatic `p^N` divisibility
- `517c027f` — T019 Stage 2: depth-N finite-singular divisibility and level compatibility
- `91aba896` — T019 Stage 2: depth-N Sah lemma and 2-class Chebotarev step
- `dd0982f0` — T019 Stage 3: depth-n Kolyvagin theorems over K and Q (`SelmerConjPow` + `Main`)
- `f9b682ed` — T019 stage 4a: `SystemOneDeep`, `SplitNeg67`, and holomorphic `Bridge37a`
- `d470bcff` — T019 stage 4b: exact CM evaluation (6, -15) and depth-n Heegner system for 37a1 over Q(sqrt(-67))
- `cc50590b` — T019 stage 4c: local vanishing and unconditional depth-n Kolyvagin headlines for 37a1 over Q(sqrt(-67)) and Q
- `be27ad9c` — T019 Stage 5: Kolyvagin structure theorem, Sha exponent bounds, and 37a1 corollaries
- *(plus this report commit)*
