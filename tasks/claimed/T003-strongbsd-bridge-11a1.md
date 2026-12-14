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

## Report

All four target stages (1–3 and the Stage 4 stretch) are complete and built under the 8 GiB memory cap with zero errors, zero warnings, zero `sorry`, zero custom `axiom`, zero `native_decide`, and zero `decide +kernel`.

### Verification command

Run from `tau-track/`:

```bash
systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
  env LEAN_NUM_THREADS=2 LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152 \
  lake build TauTrack.BSDBridge.All
```

Exit status: `0` (30,744 jobs).

### 1. Upstream definitions restated in `BSDBridge/Statements.lean`

Source read on 14 Dec 2026: `google-deepmind/formal-conjectures` (Apache-2.0 licence), commit `1888ddd409b7063999cf825847611f92f786f481`. All restated definitions live in namespace `TauTrack.BSDBridge.FormalConjectures` (to avoid collisions with Tau Ceti's `WeierstrassCurve.realPeriod`, `WeierstrassCurve.tamagawaProduct`, `WeierstrassCurve.Affine.Point.canonicalHeight`, `WeierstrassCurve.Affine.regulator`, and `WeierstrassCurve.bsdQuotient`). Mathlib/Tau Ceti dependencies already present in our pinned toolchain (`WeierstrassCurve.LFunction`, `WeierstrassCurve.LSeries`, `WeierstrassCurve.Affine.Point.naiveHeight`, `ContinuousCohomology.tateShafarevich`, `NumberField.discr`, `Meromorphic`, `meromorphicOrderAt`, `meromorphicTrailingCoeffAt`) are used directly; upstream `FormalConjecturesForMathlib/RepresentationTheory/Homological/ContCohomology/Sha.lean` is a verbatim backport of our pinned `Mathlib.RepresentationTheory.Homological.ContCohomology.Sha`.

Below is every restated definition together with its verbatim agreement status:

1. `HasMeromorphicContinuation` (`FormalConjectures/Wikipedia/HasseWeil.lean`) — **verbatim** up to namespace:
   ```lean
   def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
     Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s
   ```
2. `HasAnalyticContinuation` (`FormalConjectures/Wikipedia/HasseWeil.lean`) — **verbatim** up to namespace:
   ```lean
   def HasAnalyticContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
     (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s
   ```
3. `minimalDiscriminantExponent` (`FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/MinimalDiscriminant.lean`) — **verbatim** up to namespace and expanding `W⁄L` notation to `W.baseChange L`:
   ```lean
   def minimalDiscriminantExponent (W : WeierstrassCurve K)
       (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
     (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
       (v.adicCompletion K) ((W.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat
   ```
4. `minimalDiscriminant` (`MinimalDiscriminant.lean`) — **verbatim** up to namespace:
   ```lean
   def minimalDiscriminant (W : WeierstrassCurve K) : Ideal (𝓞 K) :=
     ∏ᶠ v : HeightOneSpectrum (𝓞 K), v.asIdeal ^ minimalDiscriminantExponent W v
   ```
5. `realPeriodIntegrand`, `realPeriod`, `complexPeriodIntegrand`, `complexPeriod`, `period` (`FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/GlobalPeriod.lean`) — **verbatim** up to namespace (and non-dot-notation calls to the restated definitions in `FormalConjectures`):
   ```lean
   def realPeriodIntegrand (W : WeierstrassCurve ℝ) (x : ℝ) : ℝ :=
     (√(W.Ψ₂Sq.eval x))⁻¹

   def realPeriod (W : WeierstrassCurve ℝ) : ℝ :=
     2 * ∫ x, realPeriodIntegrand W x

   def complexPeriodIntegrand (W : WeierstrassCurve ℂ) (x : ℂ) : ℝ :=
     ‖W.Ψ₂Sq.eval x‖⁻¹

   def complexPeriod (W : WeierstrassCurve ℂ) : ℝ :=
     4 * ∫ x : ℂ, complexPeriodIntegrand W x

   def period {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K) : ℝ :=
     (|(Algebra.norm ℚ E.Δ : ℝ)| / (minimalDiscriminant E).absNorm) ^ (1 / 12 : ℝ) *
       ∏ v : NumberField.InfinitePlace K,
         if hv : v.IsReal then realPeriod (E.map <| NumberField.InfinitePlace.embedding_of_isReal hv)
           else complexPeriod (E.map v.embedding)
   ```
6. `canonicalHeight`, `neronTatePairing`, `neronTateMatrix`, `regulator` (`FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/Regulator.lean`) — **verbatim** up to namespace:
   ```lean
   def canonicalHeight (P : W.Point) : ℝ :=
     Filter.atTop.limUnder fun n : ℕ ↦ (2 ^ n • P).naiveHeight / 4 ^ n

   def neronTatePairing (P Q : W.Point) : ℝ :=
     (canonicalHeight (P + Q) - canonicalHeight P - canonicalHeight Q) / 2

   def neronTateMatrix {ι : Type*} (P : ι → W.Point) : Matrix ι ι ℝ :=
     @Matrix.gram _ _ ℝ ⟨neronTatePairing⟩ P

   def regulator (W : WeierstrassCurve.Affine K)
       [Module.Finite ℤ (W.Point ⧸ Submodule.torsion ℤ W.Point)] : ℝ :=
     |(neronTateMatrix
       (Quotient.out ∘ Module.finBasis ℤ (W.Point ⧸ Submodule.torsion ℤ W.Point))).det|
   ```
   *Note on regulator normalisation.* The upstream `Regulator.lean` docstring remarks that over `ℚ` its height is twice Tau Ceti's height (making the rank-`r` regulator `2ʳ` times Tau Ceti's). In our pinned Tau Ceti (`main-2026-12-01`), however, `WeierstrassCurve.Affine.Point.canonicalHeight` and `WeierstrassCurve.Affine.Point.neronTatePairing` use the identical normalisation (`limUnder (2^n • P).naiveHeight / 4^n` and `(ĥ(P + Q) - ĥ(P) - ĥ(Q)) / 2`), so `FormalConjectures.regulator E.toAffine = E.toAffine.regulator` identically for every rank (`InvariantsBridge.lean`, `regulator_eq`).
7. `nonsingularReduction`, `tamagawaNumber`, `tamagawaProduct` (`FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/Tamagawa.lean`) — **verbatim** up to namespace (expanding `W⁄K` to `W.baseChange K`, `RingOfIntegers K` to `𝓞 K`, and explicit `.toProjective` coercion):
   ```lean
   def nonsingularReduction {R : Type*} [CommRing R] [IsLocalRing R] (K : Type*) [CommRing K]
       [Algebra R K] (W : WeierstrassCurve.Projective R) : Set (W.baseChange K).Point :=
     {P : (W.baseChange K).Point | ∃ q : Fin 3 → R, P.point = ⟦(algebraMap R K <| q ·)⟧ ∧
       (W.map <| IsLocalRing.residue R).Nonsingular (IsLocalRing.residue R <| q ·)}

   def tamagawaNumber {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (K : Type*)
       [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve.Projective R) : ℕ :=
     Nat.card <| Set.range fun P : (W.baseChange K).Point ↦ (P + ·) '' nonsingularReduction K W

   def tamagawaProduct {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve.Projective K) :
       ℕ :=
     ∏ᶠ v : HeightOneSpectrum (𝓞 K), tamagawaNumber (v.adicCompletion K)
       (((W.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).integralModel
         (v.adicCompletionIntegers K)).toProjective
   ```
8. `galoisRepresentation`, `tateShafarevich` (`FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/TateShafarevich.lean`) — **verbatim** up to namespace (with explicit universe annotations `.{u}` / `.{0, u, u}` / `.{u, u, u}` matching upstream's inferred universes for `{K : Type u}`):
   ```lean
   def galoisRepresentation : TopRep.{u} ℤ (Field.absoluteGaloisGroup K) := .of <|
     .ofMonoidHom {
       toFun σ := { __ := (WeierstrassCurve.Affine.Point.map (W' := W) σ.toAlgHom).toIntLinearMap }
       map_one' := by
         ext P
         simp [absoluteGaloisGroup_one_toAlgHom, point_map_id']
       map_mul' σ τ := by
         ext P
         simp [continuousLinearMap_mk_apply, absoluteGaloisGroup_mul_toAlgHom,
           WeierstrassCurve.Affine.Point.map_map] }

   def tateShafarevich [NumberField K] :
       AddSubgroup (continuousCohomology.{0, u, u} 1 (galoisRepresentation W)) :=
     ContinuousCohomology.tateShafarevich.{u, u, u}
         (fun v : InfinitePlace K ↦ v.Completion) (galoisRepresentation W) 1 ⊓
       ContinuousCohomology.tateShafarevich.{u, u, u}
         (fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K) (galoisRepresentation W) 1
   ```
9. `WeakBSD`, `bsdQuotient`, `StrongBSD` (`FormalConjectures/Millennium/BSD.lean`) — **verbatim** up to namespace, with one instance-supply replacement: upstream supplies `Module.Finite ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)` via `attribute [local instance] EllipticCurveRank.mordell_weil` (an unproved `sorry` theorem of type `Module.Finite ℤ E.Point`); here, `TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated` supplies the proved instance `WeierstrassCurve.Affine.moduleFinite_point_of_numberField`, so the statements and signatures are identical with no `sorry`:
   ```lean
   def WeakBSD : Prop :=
     ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

   def bsdQuotient [E.IsElliptic] : ℝ :=
     period E * regulator E * Nat.card (tateShafarevich E) * tamagawaProduct E.toProjective /
         (|(discr K : ℝ)|.sqrt * (Nat.card <| AddCommGroup.torsion E.Point) ^ 2 : ℝ)

   def StrongBSD [E.IsElliptic] : Prop := ∃ L : ℂ → ℂ,
     HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point ∧
       Finite (tateShafarevich E) ∧ meromorphicTrailingCoeffAt L 1 = bsdQuotient E
   ```
   The API lemmas `HasAnalyticContinuation.hasMeromorphicContinuation`, `HasMeromorphicContinuation.unique`, `weakBSD_iff_tendsto`, `WeakBSD.tendsto`, and `StrongBSD.weakBSD` are likewise restated verbatim.

### 2. Headline Lean statements proved

#### Analytic bridge (`BSDBridge/LSeriesBridge.lean`)
```lean
theorem TauTrack.BSDBridge.abscissaOfAbsConv_LFunction_le (E : WeierstrassCurve ℚ) :
    LSeries.abscissaOfAbsConv ((↑) ∘ E.LFunction) ≤ ((3 / 2 : ℝ) : EReal)

theorem TauTrack.BSDBridge.hasAnalyticContinuation_of_isContinuationOn_univ
    {E : WeierstrassCurve ℚ} {F : ℂ → ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F Set.univ) :
    FormalConjectures.HasAnalyticContinuation E F

theorem TauTrack.BSDBridge.hasMeromorphicContinuation_of_isContinuationOn_univ
    {E : WeierstrassCurve ℚ} {F : ℂ → ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F Set.univ) :
    FormalConjectures.HasMeromorphicContinuation E F

theorem TauTrack.BSDBridge.meromorphicOrderAt_eq_natCast_of_analyticAt
    {F : ℂ → ℂ} {z : ℂ} {n : ℕ}
    (hF : AnalyticAt ℂ F z) (hord : analyticOrderAt F z = (n : ℕ∞)) :
    meromorphicOrderAt F z = (n : ℤ)

theorem TauTrack.BSDBridge.meromorphicTrailingCoeffAt_eq_iteratedDeriv_div_factorial
    {F : ℂ → ℂ} {z : ℂ}
    (hF : AnalyticAt ℂ F z) (hfin : analyticOrderAt F z ≠ ⊤) :
    meromorphicTrailingCoeffAt F z =
      iteratedDeriv (analyticOrderNatAt F z) F z / ((analyticOrderNatAt F z).factorial : ℂ)

theorem TauTrack.BSDBridge.weakBSD_of_analyticOrderAt_eq_finrank (E : WeierstrassCurve ℚ)
    (hcont : ∃ F, LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F Set.univ)
    (hrank : ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
      LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U → (1 : ℂ) ∈ U →
        analyticOrderAt F 1 = Module.finrank ℤ E.toAffine.Point) :
    FormalConjectures.WeakBSD E.toAffine

theorem TauTrack.BSDBridge.weakBSD_of_birchSwinnertonDyer (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hBSD : E.BirchSwinnertonDyer)
    (hcont : ∃ F, LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F Set.univ) :
    FormalConjectures.WeakBSD E.toAffine
```

#### Invariants bridge (`BSDBridge/InvariantsBridge.lean`)
```lean
theorem TauTrack.BSDBridge.sqrt_abs_discr_rat : |(NumberField.discr ℚ : ℝ)|.sqrt = 1

theorem TauTrack.BSDBridge.regulator_eq (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    FormalConjectures.regulator E.toAffine = E.toAffine.regulator

theorem TauTrack.BSDBridge.period_eq_minimalRealPeriod (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    FormalConjectures.period E = E.minimalRealPeriod

theorem TauTrack.BSDBridge.tamagawaProduct_eq (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    FormalConjectures.tamagawaProduct E.toProjective = E.tamagawaProduct (R := ℤ)
```

#### Tate–Shafarevich isomorphism over every number field (`BSDBridge/LocalApprox.lean`, `BSDBridge/ShaBridge.lean`)
```lean
def TauTrack.BSDBridge.tateShafarevichEquivSha {K : Type u} [Field K] [NumberField K]
    (E : WeierstrassCurve K) [E.IsElliptic] :
    FormalConjectures.tateShafarevich E.toAffine ≃+ E.sha

theorem TauTrack.BSDBridge.finite_tateShafarevich_iff_finite_sha
    {K : Type u} [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic] :
    Finite (FormalConjectures.tateShafarevich E.toAffine) ↔ Finite E.sha

theorem TauTrack.BSDBridge.natCard_tateShafarevich_eq_natCard_sha
    {K : Type u} [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic] :
    Nat.card (FormalConjectures.tateShafarevich E.toAffine) = Nat.card E.sha
```
The isomorphism holds for every elliptic curve `E` over every number field `K`, proved via Milne's local coefficient-map injectivity criterion (Milne, *Arithmetic Duality Theorems*, Remark I.3.10, recalled) fed by explicit local algebraic approximation at real places (`exists_approx_two_real`) and all finite places including `p = 2` (`exists_approx_nsmul_adicCompletion`).

#### General BSD equivalence over `ℚ` and unconditional `11a1` (`BSDBridge/Main.lean`)
```lean
theorem TauTrack.BSDBridge.bsdQuotient_eq (E : WeierstrassCurve ℚ) [E.IsElliptic] [Finite E.sha] :
    FormalConjectures.bsdQuotient E.toAffine = E.bsdQuotient

theorem TauTrack.BSDBridge.strongBSD_of_birchSwinnertonDyer (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hBSD : E.BirchSwinnertonDyer) [Finite E.sha]
    (hcont : ∃ F, LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F Set.univ) :
    FormalConjectures.StrongBSD E.toAffine

theorem TauTrack.BSDBridge.weakBSD_iff_analyticOrderAt_eq_finrank (E : WeierstrassCurve ℚ)
    (hcont : ∃ F₀, LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F₀ Set.univ) :
    FormalConjectures.WeakBSD E.toAffine ↔
      ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
        LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U → (1 : ℂ) ∈ U →
          analyticOrderAt F 1 = Module.finrank ℤ E.toAffine.Point

theorem TauTrack.BSDBridge.strongBSD_iff_birchSwinnertonDyer_and_finite_sha
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hcont : ∃ F₀, LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F₀ Set.univ) :
    FormalConjectures.StrongBSD E.toAffine ↔ E.BirchSwinnertonDyer ∧ Finite E.sha

theorem TauTrack.BSDBridge.tateShafarevich_curve11a1_eq_bot :
    FormalConjectures.tateShafarevich (curve11a2.baseChange ℚ).toAffine = ⊥

theorem TauTrack.BSDBridge.bsdQuotient_curve11a1_eq_period_div_five :
    FormalConjectures.bsdQuotient (curve11a2.baseChange ℚ).toAffine =
      FormalConjectures.period (curve11a2.baseChange ℚ) / 5

theorem TauTrack.BSDBridge.weakBSD_curve11a1 :
    FormalConjectures.WeakBSD (curve11a2.baseChange ℚ).toAffine

theorem TauTrack.BSDBridge.strongBSD_curve11a1 :
    FormalConjectures.StrongBSD (curve11a2.baseChange ℚ).toAffine
```

#### Stretch curves (`BSDBridge/WeakBSDCurves.lean` and `BSDBridge/AnalyticCurves.lean`)
```lean
theorem TauTrack.BSDBridge.weakBSD_27a3 :
    FormalConjectures.WeakBSD TauTrack.S56.E27Q.toAffine

theorem TauTrack.BSDBridge.weakBSD_32a2 :
    FormalConjectures.WeakBSD TauTrack.S56.E32Q.toAffine

theorem TauTrack.BSDBridge.weakBSD_288a1 :
    FormalConjectures.WeakBSD
      (TauTrack.GrossZagier.TunnellCongruentNumber.congruentCurve 3).toAffine

theorem TauTrack.BSDBridge.weakBSD_37a1 :
    FormalConjectures.WeakBSD TauTrack.S51.E37Q.toAffine

theorem TauTrack.BSDBridge.weakBSD_389a1 :
    FormalConjectures.WeakBSD TauTrack.S52.E389Q.toAffine

theorem TauTrack.BSDBridge.tunnell_congruent_number_iff_of_weakBSD {n : ℕ}
    (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hWeak : FormalConjectures.WeakBSD
      (TauTrack.GrossZagier.TunnellCongruentNumber.congruentCurve n).toAffine) :
    TauTrack.GrossZagier.TunnellCongruentNumber.IsCongruentNumber n ↔
      (TauTrack.Siegel.Tunnell.tunnellSeries 1).coeff n = 0

theorem TauTrack.BSDBridge.hasAnalyticContinuation_17a1 :
    ∃ L, FormalConjectures.HasAnalyticContinuation TauTrack.BSDLadder.Level17.E17Q L ∧
      meromorphicOrderAt L 1 = 0 ∧ ∃ r : ℝ, 0 < r ∧ L 1 = r

theorem TauTrack.BSDBridge.weakBSD_17a1_iff_finrank_eq_zero :
    FormalConjectures.WeakBSD TauTrack.BSDLadder.Level17.E17Q.toAffine ↔
      Module.finrank ℤ TauTrack.BSDLadder.Level17.E17Q.toAffine.Point = 0

theorem TauTrack.BSDBridge.hasAnalyticContinuation_19a1 :
    ∃ L, FormalConjectures.HasAnalyticContinuation TauTrack.BSDLadder.Level19.E19Q L ∧
      meromorphicOrderAt L 1 = 0 ∧ ∃ r : ℝ, 0 < r ∧ L 1 = r

theorem TauTrack.BSDBridge.weakBSD_19a1_iff_finrank_eq_zero :
    FormalConjectures.WeakBSD TauTrack.BSDLadder.Level19.E19Q.toAffine ↔
      Module.finrank ℤ TauTrack.BSDLadder.Level19.E19Q.toAffine.Point = 0

theorem TauTrack.BSDBridge.hasAnalyticContinuation_37b1 :
    ∃ L, FormalConjectures.HasAnalyticContinuation TauTrack.BSDLadder.EichlerShimura37b.E37bQ L ∧
      meromorphicOrderAt L 1 = 0 ∧ ∃ r : ℝ, 0 < r ∧ L 1 = r

theorem TauTrack.BSDBridge.weakBSD_37b1_iff_finrank_eq_zero :
    FormalConjectures.WeakBSD TauTrack.BSDLadder.EichlerShimura37b.E37bQ.toAffine ↔
      Module.finrank ℤ TauTrack.BSDLadder.EichlerShimura37b.E37bQ.toAffine.Point = 0

theorem TauTrack.BSDBridge.hasAnalyticContinuation_43a1 :
    ∃ L, FormalConjectures.HasAnalyticContinuation TauTrack.BSDLadder.Curve43.E43Q L ∧
      L 1 = 0 ∧ ∃ k : ℕ, Odd k ∧ meromorphicOrderAt L 1 = (k : ℤ)

theorem TauTrack.BSDBridge.hasAnalyticContinuation_53a1 :
    ∃ L, FormalConjectures.HasAnalyticContinuation TauTrack.BSDLadder.Level53.E53Q L ∧
      L 1 = 0 ∧ ∃ k : ℕ, Odd k ∧ meromorphicOrderAt L 1 = (k : ℤ)

theorem TauTrack.BSDBridge.hasAnalyticContinuation_61a1 :
    ∃ L, FormalConjectures.HasAnalyticContinuation TauTrack.BSDLadder.Level61.E61Q L ∧
      L 1 = 0 ∧ ∃ k : ℕ, Odd k ∧ meromorphicOrderAt L 1 = (k : ℤ)

theorem TauTrack.BSDBridge.hasAnalyticContinuation_congruentCurve {n : ℕ}
    (hn_sq : Squarefree n) (hn8 : n % 8 = 3) :
    ∃ L, FormalConjectures.HasAnalyticContinuation
      (TauTrack.GrossZagier.TunnellCongruentNumber.congruentCurve n) L

theorem TauTrack.BSDBridge.hasAnalyticContinuation_congruentCurve_eleven :
    ∃ L, FormalConjectures.HasAnalyticContinuation
      (TauTrack.GrossZagier.TunnellCongruentNumber.congruentCurve 11) L ∧
      meromorphicOrderAt L 1 = 0

theorem TauTrack.BSDBridge.hasAnalyticContinuation_congruentCurve_nineteen :
    ∃ L, FormalConjectures.HasAnalyticContinuation
      (TauTrack.GrossZagier.TunnellCongruentNumber.congruentCurve 19) L ∧
      meromorphicOrderAt L 1 = 0

theorem TauTrack.BSDBridge.hasAnalyticContinuation_congruentCurve_219 :
    ∃ L, FormalConjectures.HasAnalyticContinuation
      (TauTrack.GrossZagier.TunnellCongruentNumber.congruentCurve 219) L ∧
      L 1 = 0 ∧ ∃ k : ℕ, 1 ≤ k ∧ meromorphicOrderAt L 1 = (k : ℤ)
```
*(Note on stretch coverage: `rg -n "finrank_point" tau-track/TauTrack/` run on 14 Dec 2026 confirmed that algebraic Mordell–Weil ranks are not yet formalized in the corpus for `17a1`, `19a1`, `37b1`, `43a1`, `53a1`, or `61a1`, nor for `congruentCurve 11` and `congruentCurve 19`; for `17a1`, `19a1`, `37b1`, and `congruentCurve 11, 19`, `WeakBSD` is reduced to `Module.finrank ℤ E.toAffine.Point = 0`.)*

### 3. `#print axioms`

Verified via `lake env lean --stdin` under the 8 GiB memory cap importing `TauTrack.BSDBridge.All`. Every one of the 42 audited declarations reports strictly `[propext, Classical.choice, Quot.sound]`:

- `hasAnalyticContinuation_of_isContinuationOn_univ`: `[propext, Classical.choice, Quot.sound]`
- `hasMeromorphicContinuation_of_isContinuationOn_univ`: `[propext, Classical.choice, Quot.sound]`
- `meromorphicOrderAt_eq_natCast_of_analyticAt`: `[propext, Classical.choice, Quot.sound]`
- `meromorphicTrailingCoeffAt_eq_iteratedDeriv_div_factorial`: `[propext, Classical.choice, Quot.sound]`
- `weakBSD_of_analyticOrderAt_eq_finrank`: `[propext, Classical.choice, Quot.sound]`
- `weakBSD_of_birchSwinnertonDyer`: `[propext, Classical.choice, Quot.sound]`
- `period_eq_minimalRealPeriod`: `[propext, Classical.choice, Quot.sound]`
- `regulator_eq`: `[propext, Classical.choice, Quot.sound]`
- `tamagawaProduct_eq`: `[propext, Classical.choice, Quot.sound]`
- `sqrt_abs_discr_rat`: `[propext, Classical.choice, Quot.sound]`
- `tateShafarevichEquivSha`: `[propext, Classical.choice, Quot.sound]`
- `finite_tateShafarevich_iff_finite_sha`: `[propext, Classical.choice, Quot.sound]`
- `natCard_tateShafarevich_eq_natCard_sha`: `[propext, Classical.choice, Quot.sound]`
- `bsdQuotient_eq`: `[propext, Classical.choice, Quot.sound]`
- `strongBSD_of_birchSwinnertonDyer`: `[propext, Classical.choice, Quot.sound]`
- `weakBSD_iff_analyticOrderAt_eq_finrank`: `[propext, Classical.choice, Quot.sound]`
- `strongBSD_iff_birchSwinnertonDyer_and_finite_sha`: `[propext, Classical.choice, Quot.sound]`
- `weakBSD_curve11a1`: `[propext, Classical.choice, Quot.sound]`
- `strongBSD_curve11a1`: `[propext, Classical.choice, Quot.sound]`
- `tateShafarevich_curve11a1_eq_bot`: `[propext, Classical.choice, Quot.sound]`
- `finite_tateShafarevich_curve11a1`: `[propext, Classical.choice, Quot.sound]`
- `natCard_tateShafarevich_curve11a1`: `[propext, Classical.choice, Quot.sound]`
- `bsdQuotient_curve11a1_eq_period_div_five`: `[propext, Classical.choice, Quot.sound]`
- `weakBSD_27a3`: `[propext, Classical.choice, Quot.sound]`
- `weakBSD_32a2`: `[propext, Classical.choice, Quot.sound]`
- `weakBSD_288a1`: `[propext, Classical.choice, Quot.sound]`
- `weakBSD_37a1`: `[propext, Classical.choice, Quot.sound]`
- `weakBSD_389a1`: `[propext, Classical.choice, Quot.sound]`
- `tunnell_congruent_number_iff_of_weakBSD`: `[propext, Classical.choice, Quot.sound]`
- `hasAnalyticContinuation_17a1`, `weakBSD_17a1_iff_finrank_eq_zero`: `[propext, Classical.choice, Quot.sound]`
- `hasAnalyticContinuation_19a1`, `weakBSD_19a1_iff_finrank_eq_zero`: `[propext, Classical.choice, Quot.sound]`
- `hasAnalyticContinuation_37b1`, `weakBSD_37b1_iff_finrank_eq_zero`: `[propext, Classical.choice, Quot.sound]`
- `hasAnalyticContinuation_43a1`, `hasAnalyticContinuation_53a1`, `hasAnalyticContinuation_61a1`: `[propext, Classical.choice, Quot.sound]`
- `hasAnalyticContinuation_congruentCurve`, `hasAnalyticContinuation_congruentCurve_eleven`, `hasAnalyticContinuation_congruentCurve_nineteen`, `hasAnalyticContinuation_congruentCurve_219`: `[propext, Classical.choice, Quot.sound]`

### 4. Files and commits

New files under `tau-track/TauTrack/BSDBridge/` (4,185 lines total):
- `tau-track/TauTrack/BSDBridge/Statements.lean` (319 lines) — commit `6b5ebe4`
- `tau-track/TauTrack/BSDBridge/LSeriesBridge.lean` (441 lines) — commit `707f056`
- `tau-track/TauTrack/BSDBridge/InvariantsBridge.lean` (941 lines) — commit `81603d3`
- `tau-track/TauTrack/BSDBridge/LocalApprox.lean` (853 lines) — commit `2af9040`
- `tau-track/TauTrack/BSDBridge/ShaBridge.lean` (970 lines) — commit `cc498c5`
- `tau-track/TauTrack/BSDBridge/Main.lean` (225 lines) — commit `b03d6a6`
- `tau-track/TauTrack/BSDBridge/WeakBSDCurves.lean` (149 lines) — commit `dff1918`
- `tau-track/TauTrack/BSDBridge/AnalyticCurves.lean` (256 lines) — commit `dff1918`
- `tau-track/TauTrack/BSDBridge/All.lean` (31 lines) — commit `a3148b6`

Claim commit: `2d75bcf` (`tasks/open/T003-strongbsd-bridge-11a1.md` → `tasks/claimed/T003-strongbsd-bridge-11a1.md`).

### 5. Existing files changed & remaining hypotheses

- **Existing files changed:** none.
- **Remaining hypotheses:** none on any unconditional theorem (`weakBSD_curve11a1`, `strongBSD_curve11a1`, `weakBSD_27a3`, `weakBSD_32a2`, `weakBSD_288a1`, `weakBSD_37a1`, `weakBSD_389a1`, `tateShafarevichEquivSha`, `bsdQuotient_eq`, and all `hasAnalyticContinuation_*` theorems).

