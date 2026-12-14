# T005: The modular parametrisation of 19a1 (and 17a1) as a `ModularBridge`

Claimed: Antigravity, 14 Dec 2026, branch task/T005-T007-heegner-round2

Base branch: `main` after pull request 21 is merged, otherwise `deep/2026-12-14-part2`.
Folder for new files: `tau-track/TauTrack/HeegnerBridge/Instances/`. Existing files that may change: none.
Size estimate: 1 000–3 000 lines. Written: 14 Dec 2026.

## Goal

`docs/STRUCTURES.md` 1.273 gives Heegner points at every prime level once a curve's modular parametrisation is
supplied as `ModularBridge N W` (`HeegnerBridge/Bridge.lean`): two functions `x`, `y` on `ℍ` in the class
`IsGamma0Fn N ℚ` (holomorphic on `ℍ`, `Γ₀(N)`-invariant, meromorphic at the cusps `∞` and `0` with rational
`q`-expansions there, the latter for `F ∘ fricke N`) satisfying the Weierstrass equation of `W`. This task builds
the instance at `N = 19` for 19a1, then at `N = 17` for 17a1, together with the Eichler–Shimura relation that
`ModularBridge.sum_pointC_fibre` takes as hypothesis.

## Target statements

1. `bridge19 : ModularBridge 19 curve19a1` (use the corpus's Weierstrass model of 19a1; grep `Curve19a1`).
   Since `X₀(19)` has genus one and is the curve, `x` and `y` can be taken as quotients of modular forms of level 19
   with rational coefficients (for instance built from `η`-quotients or the theta series of `BSDLadder/Theta19.lean`
   and the newform of `BSDLadder/X0Nineteen.lean`), with the Weierstrass equation as an identity of `q`-series
   proved by a Sturm bound or a Kronecker certificate (`BSDLadder/KroneckerCert*`).
2. The fields `mer_fricke`, `coeff_fricke`: the expansions of `x ∘ w₁₉`, `y ∘ w₁₉` at `∞`. For a curve equal to
   `X₀(19)`, `w₁₉` acts on the curve as a translation or `P ↦ −P + T` (determine which); state it as
   `x ∘ fricke 19 = …`, `y ∘ fricke 19 = …` and derive the coefficient statements.
3. The Eichler–Shimura relation: for every prime `q ≠ 19`,
   `∑ A ∈ primitiveReps q, pointC (A • τ) = a_q • pointC τ` in `W(ℂ)`, with `a_q` the trace of Frobenius (the
   corpus proves `a_q` = the newform's coefficients at 19: grep `traces19`, `modularity19`). The level-11 analogue
   is in `Heegner/Level11Kronecker.lean`; read how it is done there.
3a. The form the system needs (STRUCTURES 1.275, `HeegnerBridge/System.lean`, argument `hHecke` of
   `trace_systemPoint`): for every Kolyvagin place `q` and every `τ`,
   `∑ A ∈ primitiveReps (ℓ : ℤ), B.pointC (A • τ) = frobeniusTraceAt W q.1.v _ • B.pointC τ`, `ℓ` the Kolyvagin prime.
   Prove it in that form (via `a_ℓ = ℓ + 1 − #W(𝔽_ℓ)` and the corpus's modularity at 19).
3b. The Fricke relation as an instance of `ModularBridge.FrickeRelation bridge19 ε`
   (`HeegnerBridge/SystemConj.lean`, STRUCTURES 1.276): `P ∘ w₁₉ = ε·P + T₀` on `W(ℂ)` with `T₀` rational torsion.
   For an optimal parametrisation `ε = −w` (`w` the Atkin–Lehner eigenvalue of the newform) and `T₀ = φ(0)`.
4'. With 3, 3a, 3b and a field `K` with `[𝔫] ≠ [𝔫']` in `Cl(K)` (`ℚ(√−31)` for 19, `ℚ(√−47)` for 17; or any
   `|D| > 4N²` by `cls_ne_cls'_of_lt`), `ringClassHeegnerPointsOfFricke` gives the Heegner system up to `hfrob`.
4. The same three for 17a1 (`BSDLadder/Curve17a1.lean`, `X0Seventeen.lean`, `Theta17.lean`).
5. Stretch: 37a1, where `X₀(37)` has genus two and the parametrisation has degree two (`Heegner/Level37*.lean`:
   `X37`, `Y37`, `tauQ37`).

## What exists

- `HeegnerBridge/` (read `docs/HEEGNER-BRIDGE.md` first, especially the construction sheet and §8 on private
  declarations restated there), `IsGamma0Fn` and its closure lemmas (`add`, `mul`, `const`, `pow`, `fricke`,
  `baseChange`), `isGamma0Fn_j`, `isGamma0Fn_jN`.
- `BSDLadder/{Curve17a1, Curve19a1, X0Seventeen, X0Nineteen, Theta17, Theta19, GenusOneTheta, GenusOneHonda}.lean`
  (STRUCTURES 1.260): the curves, newforms, theta parametrisations and modularity at 17 and 19.
- Level 11 for comparison: `Heegner/Level11Kronecker.lean`, `Heegner/Level11JMap.lean`, `Heegner/Level11Identities.lean`.

## Acceptance

- `lake build TauTrack.HeegnerBridge.Instances.<Top>` under the cap, exit 0.
- `#print axioms` standard for `bridge19`, `bridge17` and the two Eichler–Shimura relations.
- A script checking the Weierstrass identity and the Fricke action on `q`-expansions in exact arithmetic.
