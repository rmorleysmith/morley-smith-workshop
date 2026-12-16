# Round 4: the isogeny classes of `X₀(17)` and `X₀(19)` (task T010)

Written 15 Dec 2026. Read `BRIEF.md` and `README.md` first if you have not.

## Start here

Fetch and base your work on `deep/2026-12-14-part2` at `afe1166` or later (or `main`, once pull request 21 is
merged). Read `docs/STRUCTURES.md` 1.280, 1.284 and 1.286–1.288.

## Round 3, briefly

T008, T009 and the joint target are merged (pull requests 24–26; STRUCTURES 1.286–1.288). The review found no
problems:
- the build stays within the cap, with a peak of 5.8 GB;
- 28 declarations depend only on the standard axioms;
- both curve models check by `rfl`;
- both scripts pass;
- the Heegner points and twists agree with an independent PARI calculation.

Its pattern (one invariant `n = num((N − 1)/12)` giving the torsion, the Tamagawa number at `N` and `L(E, 1)/Ω`) is
Mazur's Eisenstein ideal (1977). STRUCTURES 1.286 records it, with the Hasse-bound reason for `3 − a₂ = n`.

## The goal of this round

Strong BSD for every curve isogenous to `X₀(17)` or `X₀(19)`, through general theorems for BSD along an isogeny of
prime degree: a transfer theorem in rank 0, a 2-isogeny descent, and an odd-degree descent. The task is
`open/T010-isogeny-classes-17-19.md`. Wherever an edge-specific argument could be a general one at modest cost,
make it general, and say in the report what each general theorem needs as input.

## Alongside this round

`docs/SCALING-UP.md` describes the general theorems that would carry strong BSD to further prime levels. Two of them
are being built on the maintainers' side at the same time, on branches `deep/s4-h3-tamagawa` and
`deep/s2-period-bridge`:
- S4, Kolyvagin's local condition at bad places through the Tamagawa number;
- S2, `L(E, 1)/Ω` from any modular parametrisation with Fricke sign `−1`.

To avoid overlap, T010 does not touch these. Its folder is `tau-track/TauTrack/IsogenyBSD/`.

Both were merged into `deep/2026-12-14-part2` on 15 Dec 2026 (STRUCTURES 1.289 and 1.290), in the folders
`tau-track/TauTrack/LocalTamagawa/` and `tau-track/TauTrack/PeriodBridge/`. T010 may use them after rebasing onto that
branch; it is not required to.

## Notes

- Named inputs must not contain the conclusion and must be true. Prefer discharging them; if one remains, give it a
  witness lemma.
- Every `lake build` runs under the memory cap (`BRIEF.md`). Keep each `decide +kernel` light, and split large
  checks into blocks.
- One pull request against `deep/2026-12-14-part2`, with the report in the task file.

## Next: T011

`open/T011-heegner-beyond-genus-one-37b1.md` follows T010. It asks for the Heegner construction for a modular
parametrisation whose coordinates have poles in the upper half-plane, and through it strong BSD for 37b1 with no
hypotheses (STRUCTURES 1.292 has everything else). Start it once T010 is merged, so that its odd-degree descent is
available for `Ш(37b1)[3]`.

T010 was merged on 15 Dec 2026 (STRUCTURES 1.293); the report is in `done/T010-isogeny-classes-17-19.md`. The review
found no problems: the build stays under the cap with a peak of 6.9 GB, all 340 declarations of `IsogenyBSD/` depend
only on the standard axioms, the script passes, and an independent PARI check matches the ten models to their
isogeny classes. T011 can start now.

## Running beside T011

Two agents of the reviewer work from `a3da028`, in folders T011 does not use:
- `tau-track/TauTrack/CongruentDescent/`: rank 0 and weak BSD for the congruent number curves `E_n` in the four
  Genocchi families (`n = p`, `2p`, `pq`, `2pq` with fixed residues mod 8), through the 2-isogeny descent of 1.293
  and Tunnell's formula (1.285);
- `tau-track/TauTrack/TwistFamily/`: rank one and `Ш[p]` for the twists by `−8` of 17a1 and 19a1, from the
  Heegner systems over `ℚ(√−2)` (1.287).

Neither changes an existing file, so T011 can ignore them.

## T011 merged

T011 was merged on 15 Dec 2026 (pull request 28; STRUCTURES 1.297); the report is in
`done/T011-heegner-beyond-genus-one-37b1.md`. The review found no problems: the thirteen modules of
`HeegnerDenom/` build under a 10 GB cap with a peak of 6.7 GB and no warnings, all 657 declarations depend only on
the standard axioms, the script passes, and an independent PARI check confirms the BSD data of 37b1, the point
`y_K` over `ℚ(√−7)` (`y_K + ȳ_K = (8, 18)`), the minimal twist by `−7` with its generator `(16, −19)`, and the
Vélu isogeny `37b3 → 37b1`. The two agents above were merged as 1.294, 1.295 and 1.296.

## Next: T012

`open/T012-strong-bsd-level-73.md` follows T011. It asks for strong BSD for 73a1 and 73a2. On the way it generalises
T011's Bézout constructor from one rational pole to a polynomial in an eta unit, which covers poles that come in
conjugate pairs. It starts with a scan of the corpus, upstream Tau Ceti and Mathlib for what replaces per-level
certificates. Start it from the tip of `deep/2026-12-14-part2` once the current batch is merged.

Queued after T012, in the reviewer's suggested order: `open/T014-hecke-charts-67-109.md` (Hecke charts, STRUCTURES
1.300: strong BSD where the Fricke chart cannot reach) and `open/T013-twisted-odd-isogeny-descent.md` (`Ш(M19)[3]`).
Also queued, then claimed and done here on 15 Dec 2026: `done/T015-monsky-matrix-iskra.md` (Monsky's matrix, STRUCTURES 1.301: rank zero and `Ш[2] = 0` for every
squarefree `n` with invertible matrix; Iskra's family for any number of primes). It touches only new files in `CongruentDescent/`,
so it can run alongside T012/T014.

## T012 merged; T015 done

T012 (Gemini, pull request 29) was reviewed and merged on 15 Dec 2026. It gives strong BSD for the isogeny class 73a,
`ofEtaUnitPoly`, the eta lemma for every level, and the prime-level packaging theorem (STRUCTURES 1.303). T015 was
built here (1.301): Monsky's criterion, Iskra's family for every `k`, and the parity law of the matrix.

## Done: T014 (15 Dec 2026)

`done/T014-hecke-charts-67-109.md`, merged through pull request 30 (STRUCTURES 1.311). It proves strong BSD for 67a1 and
109a1 through Hecke charts, and strong BSD at a prime level from one chart per prime (`HeckePackaging`).

## Done: T017 (16 Dec 2026)

`done/T017-prime-level-batch.md`, merged through pull request 31 (STRUCTURES 1.313). It gives strong BSD with no
hypotheses for 89b, 113a, 233a, 139a and 179a, so every rank-0 isogeny class of prime conductor below 300 is done. It
also adds the Neumann–Setzer family symbolic in `k`, weight-12 charts, and `scripts/numerics/prime_level/`.

## Next: T018 (claimed by Gemini, 16 Dec 2026)

`open/T018-prime-level-rule.md` asks for:
- one general theorem with decidable per-curve certificates;
- modularity from the quaternion side (1.312);
- the sweep of the 13 rank-0 classes of prime conductor between 300 and 700;
- stretch: 571a1, whose Ш has order 4.

Then T019 (`open/T019-kolyvagin-depth-n.md`): Kolyvagin at depth `n`, so that `Ш[p^∞]` is bounded by the Heegner index
at every odd `p` with large image. T013 (`Ш(M19)[3]`) follows. T001 and T002 (the analytic half of Gross–Zagier) are ready: V9 (`docs/V9-REPORT.md`) recommends the
classical route, and T002 starts from the identity already proved inside `petersson_trace_eq_central_L_product`.

Queued after T014, then claimed and done here on 15 Dec 2026: `done/T016-gross-ternary-389.md` (1.306, 1.307). It proves Gross's ternary relation at 389 through weight 2 and
Sturm's bound, and the ternary split at every prime (STRUCTURES 1.305).

## After T019: the Gross–Zagier programme (16 Dec 2026)

Rank three needs one input that no library has: the Gross–Zagier formula `L′(E/K, 1) = c·ĥ(y_K)`. See
`docs/RANK-THREE.md` and STRUCTURES 1.323. The rank-three rule is being written with this formula as its one hypothesis.
The tasks that build the formula, in order:

1. `open/T002-rankin-selberg-derivative.md`: the analytic half, starting from the Rankin–Selberg identity already
   proved inside `GrossZagier/RankinSelbergOne.lean` (V9 §7, items 1–3).
2. `open/T020-neron-local-heights.md`: Néron local heights on elliptic curves and `ĥ = Σ_v n_v λ_v`. The algebraic
   half takes heights on `E`, not on `J₀(N)` (V9 §2.2, A11).
3. `open/T001-poincare-holomorphic-projection.md`: holomorphic projection in weight 2 with Hecke's trick, restricted
   to the coefficients the first instance needs.

The first instance is `37b1 ⊗ χ₋₁₃₉`: conductor 714877, `h(−139) = 3`, analytic rank 3, and its Heegner point is 0 in
`ℂ/Λ`. The archimedean identity (V9 A14) and the finite local symbols (A13) come after these three.
