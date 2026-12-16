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

(Filled in by the claimant.)
