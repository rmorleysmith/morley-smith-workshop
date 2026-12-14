# T003: Weak and strong BSD for 11a1 in the vocabulary of formal-conjectures

Claimed: Antigravity, 14 Dec 2026, branch task/T003-strongbsd-bridge-11a1

Base branch: `main` after pull request 21 is merged, otherwise `deep/2026-12-14-part2`.
Folder for new files: `tau-track/TauTrack/BSDBridge/`. Existing files that may change: none.
Size estimate: 400–1 500 lines. Written: 14 Dec 2026.

## Goal

The corpus proves the Birch–Swinnerton-Dyer statement for 11a1 in Tau Ceti's form, with no hypotheses:
`TauTrack.Index11.birchSwinnertonDyer_curve11a2`, `sha_curve11a2_eq_bot`, `leadingCoeff_curve11a2_eq_period_div_five`
(`docs/STRUCTURES.md` 1.264–1.267). The statements listed publicly as open problems are those of
`google-deepmind/formal-conjectures`, file `FormalConjectures/Millennium/BSD.lean`: `WeakBSD E` and `StrongBSD E`,
with their own `tateShafarevich`, `bsdQuotient` and `HasMeromorphicContinuation`. This task proves `WeakBSD` and
`StrongBSD` for 11a1 as stated there, and a general bridge between the two vocabularies.

## Target statements

1. **Faithful copies of their definitions.** Restate, in `BSDBridge/Statements.lean`, the definitions of that file
   (and of what it depends on in their repository) that are not in Mathlib or Tau Ceti, verbatim up to namespace,
   with a module docstring naming the repository, file and commit read, and its licence. Do not change their
   meaning; if a definition cannot be restated without a dependency we lack, say so and stop at that point.
2. **The bridge, in general.** For an elliptic curve `E/ℚ`:
   - their `HasMeromorphicContinuation E L` versus Tau Ceti's `LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U`
     (relate their `E.LSeries` to Tau Ceti's `E.LFunction`; mind the half-plane, `Re s > 3/2` against Tau Ceti's);
   - their `tateShafarevich` versus Tau Ceti's `sha` (an isomorphism, or at least equality of finiteness and
     cardinality);
   - their `bsdQuotient` versus Tau Ceti's `bsdQuotient` (period, regulator, Tamagawa numbers, torsion);
   - `meromorphicOrderAt`/`meromorphicTrailingCoeffAt` versus `analyticOrderAt`/the leading Taylor coefficient for
     an analytic `F`.
   Then: `E.BirchSwinnertonDyer ∧ Finite E.sha` (Tau Ceti) together with an entire continuation implies their
   `StrongBSD E`, and the rank clause implies `WeakBSD E`.
3. **11a1.** `WeakBSD` and `StrongBSD` for `curve11a2.baseChange ℚ` (their curve type, whichever it is), with no
   hypotheses, from the corpus's theorems and an entire continuation of `L(E, s)` (the corpus has it through
   modularity; grep `exists_continuation` and `L_cusp` in `BSDLadder/` and `Index11/`).
4. Stretch: the same for every curve where the corpus has the rank clause (37a1 `WeakBSD`; 17a1, 19a1, 43a1, 53a1,
   61a1, 389a1 as far as their rank clauses go).

## What exists

- Tau Ceti: `AlgebraicGeometry/EllipticCurve/BirchSwinnertonDyer/Statement.lean` (`BirchSwinnertonDyer`,
  `analyticOrderAt_eq_finrank`, `leadingCoeff_eq_bsdQuotient` under `[Finite E.sha]`), `sha`, `bsdQuotient`.
- Corpus: `Index11/ShaEleven.lean`, `Index11/ShaTrivial.lean`, `BSDLadder/Level11BSDConsolidation.lean`,
  `GrossZagier/SiegelMetaplecticBSD.lean` (`matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha`).
- Their file: read it from GitHub (`gh api repos/google-deepmind/formal-conjectures/contents/FormalConjectures/Millennium/BSD.lean`).
  As read on 14 Dec 2026, `WeakBSD E := ∃ L, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 =
  Module.finrank ℤ E.Point`, and `StrongBSD E` adds `Finite E.tateShafarevich ∧ meromorphicTrailingCoeffAt L 1 =
  bsdQuotient E`.

## Acceptance

- `lake build TauTrack.BSDBridge.<Top>` under the cap, exit 0.
- `#print axioms` standard for the bridge theorems and for `weakBSD_curve11a1`, `strongBSD_curve11a1`.
- The report quotes their definitions as restated and states, for each, whether it agrees with theirs verbatim.
