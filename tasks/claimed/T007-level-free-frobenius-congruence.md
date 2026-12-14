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

## Report

All target stages (1–2, plus the full `RingClassHeegnerPoints` assembly from a bridge, a Fricke relation, and Eichler–Shimura alone) are complete and built under the 8 GiB memory cap with zero errors, zero warnings, zero `sorry`, zero custom `axiom`, zero `native_decide`, and zero `decide +kernel`. Stage 3 (complex conjugation `(S4)`) was not taken on, as instructed.

### Verification commands

Lean build (from `tau-track/`):

```bash
systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
  env LEAN_NUM_THREADS=2 LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152 \
  lake build TauTrack.HeegnerBridge.Congruence.FrobCong
```

Exit status: `0` (0 warnings).

Exact-arithmetic numerical check (from repo root):

```bash
python3 scripts/numerics/kronecker_heegner_cong.py
```

Exit status: `0`. Checks performed in exact integer/polynomial arithmetic:
- Kronecker congruence `Φ_ℓ(X, Y) ≡ (X^ℓ − Y)(X − Y^ℓ) (mod ℓ)` at `ℓ = 3, 5, 7` by exact `q`-expansion elimination of `Φ_ℓ`;
- cyclotomic descent of `shiftProd` and `kroneckerQuot 3` for the level-19 bridge coordinates `x, y, x ∘ w₁₉, y ∘ w₁₉` (confirming `ℤ[1/2]` integrality);
- concrete Heegner congruences `j(O_{ℓ}) ≡ j(O₁)^ℓ` over `ℚ(√−7)` at `ℓ = 3, 5` and `ℚ(√−2)` at `ℓ = 7`, and coordinate congruence for the `11a1` point `(5, 5)` over `ℚ(√−7)` at `ℓ = 3, 5`.

### 1. Architecture and headline Lean statements proved

The level-free proof replaces the level-11 `q`-series calculation by a general localization and cyclotomic-descent pipeline valid at every prime level `N`:

1. **`AwayInt.lean` (517 lines):** localization `AwayInt M` (`ℤ[1/M]` as a subring of `ℚ`), coercion into `ℂ`, divisibility/unit criteria (`AwayInt.isUnit_intCast`, `AwayInt.exists_common_pow_mul_int`).
2. **`BoundedDenom.lean` (640 lines):** automatic bounded-denominator descent from `IsGamma0Fn N ℚ` into `IsGamma0Fn N (AwayInt M)` via the rational expression in `j` and `j_N` (`exists_awayInt_of_isGamma0Fn_rat`), yielding a nonzero integer denominator `bridgeDenomInt B` for any `B : ModularBridge N W`:
   ```lean
   noncomputable def bridgeDenomInt {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ}
       (B : ModularBridge N W) : ℤ

   theorem bridgeDenomInt_ne_zero {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ}
       (B : ModularBridge N W) : bridgeDenomInt B ≠ 0

   theorem bridge_isGamma0Fn_away_x {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ}
       (B : ModularBridge N W) : IsGamma0Fn N (AwayInt (bridgeDenomInt B)) B.x

   theorem bridge_isGamma0Fn_away_y {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ}
       (B : ModularBridge N W) : IsGamma0Fn N (AwayInt (bridgeDenomInt B)) B.y
   ```
3. **`CyclotomicDescent.lean` (1,245 lines):** generic cyclotomic descent of `shiftProd q g τ = ∏ k : Fin q, (X - g((τ + k)/q))` and `cyclicIsogenyPolynomial q f` for every prime `q` (including `q = 2`) and every integral domain `R` of characteristic `0` (`shiftProd_laurent_descent`, `cyclicIsogenyPolynomial_laurent_descent_and_kronecker`), giving the Kronecker congruence on `q`-expansions modulo `q`.
4. **`HeckeKronecker.lean` (809 lines):** `Γ₀(N)`-invariance and Fricke commutation of `cyclicIsogenyPolynomial` for `ℓ ≠ N`, the divided Kronecker quotients `kroneckerQuot ℓ F k` lying in `IsGamma0Fn N (AwayInt M)` (`isGamma0Fn_kroneckerQuot`), and universal cleared-denominator integrality of Heegner values via the `SL₂(ℤ)`-orbit polynomial `orbitPoly N h` (`exists_pow_mul_isIntegral_int_heegnerValue`).
5. **`LocalReduction.lean` (547 lines):** coordinatewise reduction lemma `ringClassRedAt_eq_ringClassFrobRedAt_of_coords` translating residue-field Frobenius congruences on affine coordinates in `ringClassLocalField` directly into `ringClassRedAt W place hgood f_s P = ringClassFrobRedAt W place hgood f_s f hsplit Q`.
6. **`FrobCong.lean` (606 lines):** proves `(S3)` and assembles `RingClassHeegnerPoints` in two forms:
   - **Explicit denominator bound `M`** (used when an explicit small `M`, such as `M = 2` for `bridge19` and `bridge17`, is known so that no extra bad primes are introduced):
     ```lean
     theorem frob_cong_systemPoint_of_away {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
         {M : ℤ} (hM : M ≠ 0) (hxM : IsGamma0Fn N (AwayInt M) B.x) (hyM : IsGamma0Fn N (AwayInt M) B.y)
         (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
           ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
         (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
         (hN1 : ¬ N ∣ 1) (hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1)
         (s : Finset (KolyvaginPlaceAway K W p B₁)) (_hs : s.card ≤ 2)
         (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s)
         (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))) :
         ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
             (γ • systemPoint hK hdiscr B ψ H hN1 hnd1 s) =
           ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
             (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
             (abelianGalProj
               (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
                 systemPoint hK hdiscr B ψ H hN1 hnd1 (s.erase q))

     def ringClassHeegnerPointsOfBridgeAway {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
         {M : ℤ} (hM : M ≠ 0) (hxM : IsGamma0Fn N (AwayInt M) B.x) (hyM : IsGamma0Fn N (AwayInt M) B.y)
         (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
           ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
         (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
         (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v) (ε : ℤ)
         (hN1 : ¬ N ∣ 1) (hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1)
         (hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)})
         (hHecke : ∀ (q : KolyvaginPlaceAway K W p B₁) (τ : ℍ),
           ∑ A ∈ primitiveReps ((kolyvaginPrime K W p B₁ q : ℕ) : ℤ),
             B.pointC (toGLReal (Nat.cast_ne_zero.mpr (kolyvaginPrime_prime q).ne_zero) A • τ) =
               frobeniusTraceAt W q.1.v (hgood q.1.v q.2) • B.pointC τ)
         (F : B.FrickeRelation ε) :
         RingClassHeegnerPoints hK hdiscr σ₀ W p B₁ hgood ε
           (heegnerYK hK hdiscr B ψ H p B₁ hN1 hnd1)
     ```
   - **Fully automatic level-free assembly** (taking no denominator witness at all, enlarging a base finite bad-prime set `B₀` by the finitely many primes dividing `bridgeDenomInt B`):
     ```lean
     def bridgeBadPrimes (B₀ : Set (HeightOneSpectrum (𝓞 ℚ))) : Set (HeightOneSpectrum (𝓞 ℚ))

     theorem finite_bridgeBadPrimes {B₀ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₀ : B₀.Finite) :
         (bridgeBadPrimes B B₀).Finite

     theorem frob_cong_systemPoint {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
         (hB₁ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
           ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ bridgeDenomInt B))
         (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
         (hN1 : ¬ N ∣ 1) (hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1)
         (s : Finset (KolyvaginPlaceAway K W p B₁)) (hs : s.card ≤ 2)
         (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s)
         (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))) : ...

     def ringClassHeegnerPointsOfBridge (B₀ : Set (HeightOneSpectrum (𝓞 ℚ)))
         (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
         (hgood₀ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₀ → HasGoodReductionAt W v) (ε : ℤ)
         (hN1 : ¬ N ∣ 1) (hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1)
         (hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)})
         (hHecke : ...) (F : B.FrickeRelation ε) :
         RingClassHeegnerPoints hK hdiscr σ₀ W p (bridgeBadPrimes B B₀)
           (fun v hv ↦ hgood₀ v fun h ↦ hv (Or.inl h)) ε
           (heegnerYK hK hdiscr B ψ H p (bridgeBadPrimes B B₀) hN1 hnd1)
     ```

### 2. `#print axioms`

Verified via `lake env lean --stdin` under the 8 GiB memory cap importing `TauTrack.HeegnerBridge.Congruence.FrobCong`:

- `TauTrack.HeegnerBridge.Congruence.frob_cong_systemPoint_of_away`: `[propext, Classical.choice, Quot.sound]`
- `TauTrack.HeegnerBridge.Congruence.frob_cong_systemPoint`: `[propext, Classical.choice, Quot.sound]`
- `TauTrack.HeegnerBridge.Congruence.ringClassHeegnerPointsOfBridgeAway`: `[propext, Classical.choice, Quot.sound]`
- `TauTrack.HeegnerBridge.Congruence.ringClassHeegnerPointsOfBridge`: `[propext, Classical.choice, Quot.sound]`

### 3. Files and commits

New files under `tau-track/TauTrack/HeegnerBridge/Congruence/` (4,364 lines total) and `scripts/numerics/` (532 lines):
- `tau-track/TauTrack/HeegnerBridge/Congruence/AwayInt.lean` (517 lines) — commit `658d029`
- `tau-track/TauTrack/HeegnerBridge/Congruence/BoundedDenom.lean` (640 lines) — commit `658d029`
- `tau-track/TauTrack/HeegnerBridge/Congruence/CyclotomicDescent.lean` (1,245 lines) — commit `e3d84ab`
- `tau-track/TauTrack/HeegnerBridge/Congruence/HeckeKronecker.lean` (809 lines) — commit `7982c3f`
- `tau-track/TauTrack/HeegnerBridge/Congruence/LocalReduction.lean` (547 lines) — commit `e9d4690`
- `tau-track/TauTrack/HeegnerBridge/Congruence/FrobCong.lean` (606 lines) — commit `a8ba109`
- `scripts/numerics/kronecker_heegner_cong.py` (532 lines) — commit `a8ba109`

Claim commit: `e97e301` (`tasks/open/T007-level-free-frobenius-congruence.md` → `tasks/claimed/T007-level-free-frobenius-congruence.md`).

### 4. Existing files changed & follow-up notes

- **Existing files changed:** none (`ModularBridge`, `FrickeRelation`, and all files outside `HeegnerBridge/Congruence/` and `HeegnerBridge/Instances/` are untouched).
- **Remaining hypotheses:** none beyond the bridge, Fricke relation, Eichler–Shimura relation, good reduction away from `B₀`, and non-degeneracy `[𝔫] ≠ [𝔫']`. In `ringClassHeegnerPointsOfBridge`, no denominator witness is required; `ringClassHeegnerPointsOfBridgeAway` is additionally provided so concrete bridges with small explicit denominators (such as `M = 2` for `19a1` and `17a1`) keep minimal excluded prime sets.
- **Note on higher-conductor generality:** `frob_cong_systemPoint_of_away` and `frob_cong_systemPoint` do not use the `_hs : s.card ≤ 2` hypothesis in their proofs; they hold verbatim for squarefree Kolyvagin conductors of arbitrary cardinality if `RingClassHeegnerPoints` is ever generalized beyond `s.card ≤ 2`.
