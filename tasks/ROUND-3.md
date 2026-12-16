# Round 3: StrongBSD for 19a1 and 17a1 (tasks T008 and T009)

Written 14 Dec 2026. Read `BRIEF.md` and `README.md` first if you have not.

**Done 15 Dec 2026.** T008 and T009 and the joint target are merged into `deep/2026-12-14-part2` (pull requests 24–26; `docs/STRUCTURES.md` 1.286–1.288). Both task files are in `tasks/done/`.

## Start here

Fetch and base your work on `deep/2026-12-14-part2` at `f31e480` or later (or `main`, once pull request 21 is
merged). Read `docs/STRUCTURES.md` 1.279 for what round 2 delivered.

## Round 2, briefly

T005 and T007 are merged (pull request 23; STRUCTURES 1.279):
- the Frobenius congruence (S3) at every prime level;
- `ringClassHeegnerPointsOfBridge`;
- the Heegner systems of 19a1 over `ℚ(√−31)` and 17a1 over `ℚ(√−47)`, with nothing assumed.

The review found the build, the axioms and both scripts clean. One correction came from the spec, not from your
work: the Fricke sign of an optimal parametrisation is `ε = w`, the Atkin–Lehner eigenvalue, not `−w`. For both
curves `a_N = +1` and `w = ε = −1`; the Lean statements were already right. The docstrings of `SystemConj.lean`,
`HEEGNER-BRIDGE.md` §9 and the T005 file are corrected.

## The goal of this round

`FormalConjectures.StrongBSD E19Q.toAffine` and `FormalConjectures.StrongBSD E17Q.toAffine` are the strong
Birch–Swinnerton-Dyer conjecture in the formulation of formal-conjectures, as T003 restated it. 11a1 already has it
(`strongBSD_curve11a1`, 1.278). These would be the second and third curves.

The chain is the one 11a1 follows:

| Step | 11a1 | 19a1 and 17a1 |
|---|---|---|
| Heegner system | `heegnerPoints_11a1_Kneg7` (class number one, base point as data) | **T008** (round 2 gave it over `ℚ(√−31)`, `ℚ(√−47)`; T008 moves it to a field where `y_K` is explicit) |
| (h5): `y_K ∉ pE(K)` | `Index11/AllPrimes`, `Saturation` | **T008** |
| Large image, local condition (h3) | `LargeImage/Curves`, `localCondition_curve11a2` | **T009** |
| Kolyvagin: rank 0 and `Ш[p] = 0` for `p` outside a small set | `kolyvagin_11a1_Kneg7_of_ne_eleven` | assembly |
| `Ш[N] = 0` | `Index11/ShaEleven` | **T009** |
| `Ш[p] = 0` at the small primes | `Velu11`, `SelmerBound11` (`p = 2, 5`) | **T009** (`p = 2`; `p = 3` for 19a1) |
| `Ш = 0` | `Index11/ShaTrivial` | assembly |
| BSD quotient and `L(E, 1)/Ω` | `Level11BSDConsolidation` | **T009** |
| `StrongBSD` | `strongBSD_curve11a1` | assembly |

T008 and T009 are independent and can run in parallel.

## Milestones

1. **`WeakBSD` for 19a1 and 17a1** (T009, step 1). `AnalyticCurves.lean` already reduces it to rank 0, so a
   descent finishes it. Commit and report this on its own.
2. **Kolyvagin for 19a1 and 17a1** (after T008, steps 3–4, and T009, steps 2–3):
   - `kolyvagin_19a1`: rank 0 and `Ш(19a1)[p] = 0` for every prime `p ∉ {2, 3, 19}`;
   - `kolyvagin_17a1`: the same for every prime `p ∉ {2, 17}`.
3. **The joint target**, in a new file `BSDBridge/StrongBSDCurves.lean`:
   - `sha_E19Q_eq_bot`, `sha_E17Q_eq_bot`;
   - `birchSwinnertonDyer_E19Q`, `birchSwinnertonDyer_E17Q`;
   - **`strongBSD_curve19a1`**, **`strongBSD_curve17a1`**, through `strongBSD_of_birchSwinnertonDyer` and
     `exists_isContinuationOn_univ_E19Q` / `_E17Q`.

   The task that finishes second writes this file; T009 writes it if both finish together.

## Toward general statements

The goal behind these curves is general. The three curves `X₀(11)`, `X₀(17)` and `X₀(19)` are the prime levels
where `X₀(N)` itself is the elliptic curve. Wherever it costs little more than the instance, prove a step once for
such an `N` and instantiate it:
- the base point;
- the CM evaluation;
- large image from a trace;
- `Ш[N]` from the split node;
- `L(E, 1)/Ω` from the order of `φ(0)`.

A theorem of the form "for a prime `N` with this finite data, `StrongBSD` holds" with 11a1, 17a1 and 19a1 as
instances is the strongest outcome of this round. When a general form costs too much, record in the task report
what it would need.

## Notes

- `ModularBridge`, `FrickeRelation` and `RingClassHeegnerPoints` are shared. Keep their fields unchanged.
- Named inputs must not contain the conclusion and must be true. Prefer discharging them; if one remains, give it a
  witness lemma.
- Every `lake build` runs under the memory cap (`BRIEF.md`). Keep each `decide +kernel` light, and split large
  checks into blocks.
- One pull request per task against `deep/2026-12-14-part2`, as in round 2, with the report in the task file.
