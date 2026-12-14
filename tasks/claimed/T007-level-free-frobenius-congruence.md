# T007: The Frobenius congruence (S3) of Heegner systems at every prime level

Claimed: Antigravity, 14 Dec 2026, branch task/T005-T007-heegner-round2

Base branch: `main` after pull request 21 is merged, otherwise `deep/2026-12-14-part2`.
Folder for new files: `tau-track/TauTrack/HeegnerBridge/Congruence/`. Existing files that may change: none.
Size estimate: 1 500–3 500 lines. Written: 14 Dec 2026.

## Goal

`docs/STRUCTURES.md` 1.273 and 1.275 build the Heegner system of a curve with a `ModularBridge N W`
(`HeegnerBridge/`) over all Kolyvagin conductors, with the fields `y`, `trace` and `trace_y_empty` of
`RingClassHeegnerPoints` (`Kolyvagin/`) proved. This task proves the field `frob_cong` for `systemPoint`, at every
prime level: the Heegner point of conductor `n·ℓ` reduces, at the prime of `K[nℓ]` above the Kolyvagin prime `ℓ`, to
the Frobenius image of the reduction of the point of conductor `n` (Gross 1991, Prop. 3.7). Read the field's exact
statement in `RingClassHeegnerPoints` and the arguments `hfrob` of `ringClassHeegnerPointsOf` in
`HeegnerBridge/System.lean`; the theorem to prove is that argument, for `systemPoint`. Since STRUCTURES 1.276 it is the only argument of `ringClassHeegnerPointsOfFricke` (`HeegnerBridge/SystemConj.lean`) taken from the structure's fields; the final deliverable is a definition of `RingClassHeegnerPoints` from a bridge, a Fricke relation and the Eichler–Shimura relation alone.

## Target statements

1. The Kronecker congruence `Φ_ℓ(X, Y) ≡ (X^ℓ − Y)(X − Y^ℓ) mod ℓ` in the form needed for the functions of
   the class `IsGamma0Fn N R` through their rational expressions (`exists_rational_expression`, `RatExpr`): for each
   `F` in the class, the Hecke images of `F` at a Heegner point are congruent to `F(τ)^ℓ` modulo a prime above `ℓ`.
2. The congruence for the coordinates of `B.point`, and from it `frob_cong` for `systemPoint`, with hypotheses only
   those already in `trace_systemPoint` (plus integrality of `x`, `y` away from a finite set if needed; such a
   hypothesis must be true and stated as a bridge field or argument, never containing the congruence).
3. Stretch: the remaining fields `τ₀`, `σ'`, `t`, `conj_y` are (S4), handled elsewhere; do not take them on.

## What exists

- The level-11 proof: `Heegner/Level11Kronecker.lean` and §5 of `Heegner/Level11HeegnerSystem.lean` (about 870
  lines); `Heegner/ModularPolynomialKronecker.lean`. Translate the argument into the level-free setting; do not copy
  the level-11 `q`-series.
- `HeegnerBridge/` (all files; account `docs/HEEGNER-BRIDGE.md`, read first), `Kolyvagin/` (the structure and the
  Frobenius-at-a-prime API used there).
- TauCeti: grep `Kronecker`, `modularPoly`, `cyclicIsogenyPolynomial` before writing any congruence of modular
  polynomials.

## Acceptance

- `lake build TauTrack.HeegnerBridge.Congruence.<Top>` under the cap, exit 0.
- `#print axioms` standard for the theorem giving `frob_cong` for `systemPoint`.
- A script checking the Kronecker congruence for `Φ_ℓ` at `ℓ = 3, 5, 7` on the coefficient level, and one Heegner
  congruence at level 11 or 19 numerically in exact arithmetic.
