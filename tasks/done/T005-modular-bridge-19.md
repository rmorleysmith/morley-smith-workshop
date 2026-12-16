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
   For an optimal parametrisation `ε = w` (`w` the Atkin–Lehner eigenvalue of the newform) and `T₀ = φ(0)`.
   (Corrected 14 Dec 2026 at review: the spec first said `ε = −w`, which was wrong.)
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

## Report

Target stages 1, 2, 3, 3a, 3b, 4', and 4, together with the Round 2 joint targets `ringClassHeegnerPoints19` (over `ℚ(√−31)`) and `ringClassHeegnerPoints17` (over `ℚ(√−47)`), are complete and built under the 8 GiB memory cap with zero errors, zero warnings, zero `sorry`, zero custom `axiom`, zero `native_decide`, and zero `decide +kernel`. Stage 5 (stretch `37a1`) was not attempted; see the follow-up note below.

### Verification commands

Lean builds (from `tau-track/`, run sequentially under the cap):

```bash
systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
  env LEAN_NUM_THREADS=2 LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152 \
  lake build TauTrack.HeegnerBridge.Instances.HeegnerSystem19

systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
  env LEAN_NUM_THREADS=2 LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152 \
  lake build TauTrack.HeegnerBridge.Instances.HeegnerSystem17
```

Exit status: `0` for both (0 warnings).

Exact-arithmetic numerical check (from repo root):

```bash
python3 scripts/numerics/heegner_bridge_19_17.py
```

Exit status: `0`. Checks performed in exact integer/rational `q`-series arithmetic:
- integral Gram isometry `Pᵀ * gB.G * P = gB.A` with `P² = −I₄` for both `19a1` (`Level19.gB`) and `17a1` (`Level17.gB`);
- Weierstrass equation on `(x(q), y(q))` identically through `q^39` (`19a1`) and `q^35` (`17a1`);
- rational torsion orders `T₁₉ = (5, −10)` (order `3` on `19a1`) and `T₁₇ = (7, −21)` (order `4` on `17a1`);
- Fricke action `P(w_N τ) = −P(τ) + T₀` on `q`-expansions identically through `q^43`/`q^42` (`19a1`) and `q^39`/`q^38` (`17a1`), matching `ε = −1` (`w = +1`, since `a_N = −1` and the Atkin–Lehner sign of the theta difference is `−N τ²`).
  *Review note (14 Dec 2026): the Lean result `ε = −1` is right; the parenthesis is not. For 19a1 and 17a1, `a_N = +1`
  (split multiplicative reduction, `card19_19`, `card17_17`), so `w = −a_N = −1`, and `ε = w`. The spec's `ε = −w` was
  the source of the slip.*

### 1. Generic genus-one machinery and concrete headline Lean statements proved

Rather than duplicating proofs for `19a1` and `17a1`, the modular parametrisation, Fricke relation, `ℤ[1/2]` integrality, and Eichler–Shimura relation are proved once for any `GenusOneCurve D P WZ` (`BSDLadder/GenusOneHonda.lean`) whose underlying quaternary lattice pair admits an integral Gram isometry `Pᵀ * D.b.G * P = D.b.A` with `P² = −I₄`:

1. **`QuadraticSplit.lean` (533 lines):** generic prime splitting `splitIdeal`, `splitHeegnerPrime`, and non-degeneracy `cls_ne_cls'_one_of_no_norm_sol` in `QuadraticAlgebra ℚ (-m) 1`, instantiated for:
   - `Kneg31 := QuadraticAlgebra ℚ (-8) 1` (`ℚ(√−31)`): `finrank_Kneg31`, `discr_Kneg31`, `heegnerPrime19Neg31` (`𝔫 = (19, ω − 6)`, `𝔫' = (19, ω + 5)`), `heegnerPrime19Neg31_mul`, `heegnerPrime19Neg31_cls_ne_one`;
   - `Kneg47 := QuadraticAlgebra ℚ (-12) 1` (`ℚ(√−47)`): `finrank_Kneg47`, `discr_Kneg47`, `heegnerPrime17Neg47` (`𝔫 = (17, ω − 8)`, `𝔫' = (17, ω + 7)`), `heegnerPrime17Neg47_mul`, `heegnerPrime17Neg47_cls_ne_one`.
2. **`GenusOneFricke.lean` (965 lines):** theta-series Fricke transformation `thetaForm (fricke N τ) = -N τ² * thetaForm τ` from the Gram isometry, Fricke identities for `fMF, wMF, gMF, gFrickeMF, hFrickeMF`, the Eichler integral `eich D`, complex uniformization `expCurve (WZ⁄ℚ)`, and `AwayInt 2` Laurent-quotient and cusp-limit lemmas.
3. **`GenusOneBridge.lean` (1,555 lines):** global period-lattice avoidance `eich_notMem_lattice` (by comparing the `3k`-th and `≥ (3k + 1)`-st analytic orders at a putative period), generic `modularBridge` with `IsGamma0Fn N (AwayInt 2)` coordinates (`isGamma0Fn_away2_bridgeX`, `isGamma0Fn_away2_bridgeY`), generic `frickeRelation` (`ε = −1`, with `T₀ = φ(0)` read from the leading coefficients of `gFrickeZ` and `hFrickeZ`), and generic Eichler–Shimura `sum_pointC_primitiveReps_eq` matching `frobeniusTraceAt`.
4. **`Bridge19.lean` (256 lines)** and **`Bridge17.lean` (158 lines):** shared unimodular `frickeMat` satisfying `Pᵀ * gB.G * P = gB.A` at both levels, computable low-coefficient evaluators `gFrickeF`/`hFrickeF` up to `q^7`, rational torsion points `T19 = (5, −10)` (order `3`) and `T17 = (7, −21)` (order `4`), and the bridge/Fricke/Hecke declarations:
   ```lean
   noncomputable def bridge19 : ModularBridge 19 E19Q
   theorem isGamma0Fn_away2_bridge19_x : IsGamma0Fn 19 (AwayInt 2) bridge19.x
   theorem isGamma0Fn_away2_bridge19_y : IsGamma0Fn 19 (AwayInt 2) bridge19.y
   noncomputable def fricke19 : bridge19.FrickeRelation (-1)
   theorem hecke19 (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ∉ badPrimes19) (τ : ℍ) :
       ∑ A ∈ primitiveReps ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ),
           bridge19.pointC
             (toGLReal (Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero) A • τ) =
         frobeniusTraceAt E19Q v (hasGoodReductionAt_E19Q_of_not_mem v hv) • bridge19.pointC τ

   noncomputable def bridge17 : ModularBridge 17 E17Q
   theorem isGamma0Fn_away2_bridge17_x : IsGamma0Fn 17 (AwayInt 2) bridge17.x
   theorem isGamma0Fn_away2_bridge17_y : IsGamma0Fn 17 (AwayInt 2) bridge17.y
   noncomputable def fricke17 : bridge17.FrickeRelation (-1)
   theorem hecke17 (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ∉ badPrimes17) (τ : ℍ) :
       ∑ A ∈ primitiveReps ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ),
           bridge17.pointC
             (toGLReal (Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero) A • τ) =
         frobeniusTraceAt E17Q v (hasGoodReductionAt_E17Q_of_not_mem v hv) • bridge17.pointC τ
   ```
5. **Joint targets — `HeegnerSystem19.lean` (84 lines) and `HeegnerSystem17.lean` (84 lines):** combine T005 and T007 (`ringClassHeegnerPointsOfBridgeAway` with `M = 2`), yielding minimal excluded prime sets `badPrimes19 = {2, 19}` and `badPrimes17 = {2, 17}`:
   ```lean
   def ringClassHeegnerPoints19_of_field {K : Type} [Field K] [NumberField K]
       [IsGalois ℚ K] [NumberField.IsTotallyComplex K] [DecidableEq K]
       (hK : Module.finrank ℚ K = 2)
       (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
       (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K 19)
       (hnd1 : H.cls hK 1 not_19_dvd_one ≠ H.cls' hK 1 not_19_dvd_one)
       (hmul : H.𝔫 * H.𝔫' = Ideal.span {(19 : 𝓞 K)})
       (p : ℕ) [Fact p.Prime] (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) :
       RingClassHeegnerPoints hK hdiscr σ₀ E19Q p badPrimes19
         hasGoodReductionAt_E19Q_of_not_mem (-1)
         (heegnerYK hK hdiscr bridge19 ψ H p badPrimes19 not_19_dvd_one hnd1)

   def ringClassHeegnerPoints19
       (ψ : SeparableClosure Kneg31 →+* ℂ) (p : ℕ) [Fact p.Prime]
       (σ₀ : Kneg31 →ₐ[ℚ] SeparableClosure ℚ) :
       RingClassHeegnerPoints finrank_Kneg31 discr_Kneg31_ne σ₀ E19Q p badPrimes19
         hasGoodReductionAt_E19Q_of_not_mem (-1)
         (heegnerYK finrank_Kneg31 discr_Kneg31_ne bridge19 ψ heegnerPrime19Neg31 p badPrimes19
           not_19_dvd_one heegnerPrime19Neg31_cls_ne_one)

   def ringClassHeegnerPoints17_of_field ... :
       RingClassHeegnerPoints hK hdiscr σ₀ E17Q p badPrimes17
         hasGoodReductionAt_E17Q_of_not_mem (-1)
         (heegnerYK hK hdiscr bridge17 ψ H p badPrimes17 not_17_dvd_one hnd1)

   def ringClassHeegnerPoints17
       (ψ : SeparableClosure Kneg47 →+* ℂ) (p : ℕ) [Fact p.Prime]
       (σ₀ : Kneg47 →ₐ[ℚ] SeparableClosure ℚ) :
       RingClassHeegnerPoints finrank_Kneg47 discr_Kneg47_ne σ₀ E17Q p badPrimes17
         hasGoodReductionAt_E17Q_of_not_mem (-1)
         (heegnerYK finrank_Kneg47 discr_Kneg47_ne bridge17 ψ heegnerPrime17Neg47 p badPrimes17
           not_17_dvd_one heegnerPrime17Neg47_cls_ne_one)
   ```

### 2. `#print axioms`

Verified via `lake env lean --stdin` under the 8 GiB memory cap importing `TauTrack.HeegnerBridge.Instances.HeegnerSystem19` and `TauTrack.HeegnerBridge.Instances.HeegnerSystem17`:

- `TauTrack.HeegnerBridge.Instances.bridge19`: `[propext, Classical.choice, Quot.sound]`
- `TauTrack.HeegnerBridge.Instances.fricke19`: `[propext, Classical.choice, Quot.sound]`
- `TauTrack.HeegnerBridge.Instances.hecke19`: `[propext, Classical.choice, Quot.sound]`
- `TauTrack.HeegnerBridge.Instances.bridge17`: `[propext, Classical.choice, Quot.sound]`
- `TauTrack.HeegnerBridge.Instances.fricke17`: `[propext, Classical.choice, Quot.sound]`
- `TauTrack.HeegnerBridge.Instances.hecke17`: `[propext, Classical.choice, Quot.sound]`
- `TauTrack.HeegnerBridge.Instances.ringClassHeegnerPoints19`: `[propext, Classical.choice, Quot.sound]`
- `TauTrack.HeegnerBridge.Instances.ringClassHeegnerPoints19_of_field`: `[propext, Classical.choice, Quot.sound]`
- `TauTrack.HeegnerBridge.Instances.ringClassHeegnerPoints17`: `[propext, Classical.choice, Quot.sound]`
- `TauTrack.HeegnerBridge.Instances.ringClassHeegnerPoints17_of_field`: `[propext, Classical.choice, Quot.sound]`

### 3. Files and commits

New files under `tau-track/TauTrack/HeegnerBridge/Instances/` (3,635 lines total) and `scripts/numerics/` (293 lines):
- `tau-track/TauTrack/HeegnerBridge/Instances/QuadraticSplit.lean` (533 lines) — commit `85d0926`
- `tau-track/TauTrack/HeegnerBridge/Instances/GenusOneFricke.lean` (965 lines) — commit `7de7e7c`
- `tau-track/TauTrack/HeegnerBridge/Instances/GenusOneBridge.lean` (1,555 lines) — commit `705bc6e`
- `tau-track/TauTrack/HeegnerBridge/Instances/Bridge19.lean` (256 lines) — commit `e99e515`
- `tau-track/TauTrack/HeegnerBridge/Instances/Bridge17.lean` (158 lines) — commit `13ea7b0`
- `tau-track/TauTrack/HeegnerBridge/Instances/HeegnerSystem19.lean` (84 lines) — commit `aa9b142`
- `tau-track/TauTrack/HeegnerBridge/Instances/HeegnerSystem17.lean` (84 lines) — commit `951a4e6`
- `scripts/numerics/heegner_bridge_19_17.py` (293 lines) — commit `658d029`

Claim commit: `e97e301` (`tasks/open/T005-modular-bridge-19.md` → `tasks/claimed/T005-modular-bridge-19.md`).

### 4. Existing files changed & follow-up notes

- **Existing files changed:** none (`ModularBridge`, `FrickeRelation`, and all existing files in the repository are unchanged).
- **Genus-one reusability:** `GenusOneFricke` and `GenusOneBridge` apply uniformly to any prime-level `GenusOneCurve D P WZ` admitting an integral Gram isometry `Pᵀ * D.b.G * P = D.b.A` with `P² = −I₄`. Adding another genus-one prime level requires only a 4×4 matrix check, a rational torsion point `T₀`, and `8` coefficients of `gFrickeZ`/`hFrickeZ` (~150 lines, as in `Bridge17.lean`).
- **Stretch target `37a1` (not attempted):** `X₀(37)` has genus `2` and degree-`2` modular parametrisation (`Heegner/Level37*.lean`: `X37`, `Y37`, `tauQ37`), so it does not factor through `GenusOneCurve`. Wiring `37a1` into `ModularBridge 37` and T007's `ringClassHeegnerPointsOfBridge` needs only: (i) `IsGamma0Fn 37 ℚ` witnesses for `X37`, `Y37`, (ii) the Fricke relation `P(w₃₇ τ) = +P(τ)` (`ε = +1`, `T₀ = 0`, matching root number `−1` / Atkin–Lehner eigenvalue `−1`), and (iii) the Eichler–Shimura relation for `X37, Y37` via `BSDLadder/EichlerShimura37*`.
- **Toward `StrongBSD` for `19a1` and `17a1`:** `ringClassHeegnerPoints19` and `ringClassHeegnerPoints17` now supply the full Kolyvagin input for both curves over `ℚ(√−31)` and `ℚ(√−47)` (and over any Heegner field via `*_of_field`), with minimal excluded sets `{2, 19}` and `{2, 17}`. Combining them with Kolyvagin's theorem (`Kolyvagin/`), surjectivity of `ρ̄_p` (`LargeImage/`), local unramified hypotheses (`Unramified/`), and non-divisibility of `y_K` gives the `p`-part of `Ш` and algebraic rank `0`, closing `WeakBSD` and `StrongBSD` alongside the central `L`-values already in `BSDLadder/`.
