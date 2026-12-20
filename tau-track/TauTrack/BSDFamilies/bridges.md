# From the Challenge to the workshop

A proof plan for the future `TauTrack.BSDFamilies.Solution`. The [Challenge](Challenge.lean)
and Solution must be independent modules. Reproduce the exposed public declarations
in the Solution under the **same names**, then supply the proofs in place of the
twelve holes. Import [Headline](../External/Headline.lean) on the proof side. Avoid
importing the Challenge into the Solution. The comparator selects theorems only.

## Reading the comparisons

Below `C` means `BSDFamilies`, `X` means `TauTrack.External`, `F` means
`BSDFamilies.FormalConjectures`, `G` means `TauTrack.BSDBridge.FormalConjectures`
and `B` means `TauTrack.BSDBridge`. These are abbreviations on this page.
E and W range over elliptic equations over ℚ, p over primes, D over ℤ, t and n over
ℚ unless cast from ℤ, and r over ℚ. Each displayed equality of functions can
equally be used pointwise. The [inventory](inventory.md) gives defining modules.

**Status.** A comparison mentioning C or F is new. “Unfold” means no additional
mathematical lemma is needed **when bodies are visible**. “Existing” identifies
a reusable library theorem. “Tested” means an isolated Lean check in one
in-memory module, with no holes. It used the actual pinned Tau Ceti modules
and, where indicated, the workshop definition bodies copied into a test namespace.
It did not import or rebuild the port of Headline. Visibility must be checked again
after that port. The C-to-X assembly below remains to be implemented.

## Equations and the integer amplitude

The exact model comparisons are

```text
C.E17Q  = TauTrack.BSDLadder.Level17.E17Q
C.E73Q  = TauTrack.Level73.E73Q
C.E89Q  = TauTrack.Level89.E89Q
C.E113Q = TauTrack.Level113.E113Q
C.twist E t n = E.quadraticTwistOf t n
```

Unfold the base equations over ℤ and then base change to ℚ. At 89 and 113 the
right sides use `nsE1 1` and `nsE1 (-2)`. The literal last coefficients 5 and −7
agree by reduction with `4*k+1` (tested). No model isomorphism or normalization
factor is involved. The equation comparison for the twist was tested with
`import all TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic`. Use
that visibility in a private proof. The two proofs of ellipticity agree by
proof irrelevance after the model rewrite. The workshop's
`TauTrack.Corners.InertTwists.twist_elliptic` already supplies the other instance.

For each of **17, 73, 89, 113**, replace N in the following identifiers by the
decimal level. The class index has type Fin 2, Fin 6, Fin 8, Fin 10 respectively.

```text
C.tf                  = TauTrack.Siegel.LatticeCholesky.tf
C.ternSet             = TauTrack.Siegel.LatticeCholesky.ternSet
C.gramN               = TauTrack.TernarySplit.QN.SN
C.psiN_0              = TauTrack.TernarySplit.QN.psiN_0
C.embN D i            = TauTrack.GrossPrime.QN.embN D i
C.ampN D              = TauTrack.Corners.ShaAmplitude.LevelN.ampN D
(C.ampN D / 2).natAbs = (TauTrack.Corners.ShaAmplitude.LevelN.ampN D / 2).natAbs
```

Unfold the named vectors and the individual matrices. All four function
equalities for the amplitudes passed `rfl` with the extracted library data and
the shared coordinate formula. The sign, class order and use of **all** integral
vectors matter. There is no division by automorphisms or by 2 in `embN`.
The target is −D. Division by 2 takes place in ℤ before `natAbs`.
`FamilyData.mod_four` supplies A ≡ 2 modulo 4 for the family.

## Analytic and cohomological terms

Mathlib's `WeierstrassCurve.LFunction` and `WeierstrassCurve.LSeries` are shared.
Tested below, `Entire` drops only openness, preconnectedness and membership facts
for the whole plane. Keep the existence of a point to the right of the abscissa.
The meromorphic predicate in weak and strong BSD instead uses Re(s) > 3/2.

For matching arguments in the [BSD source](../BSDBridge/Statements.lean), the
following are the required equalities under the same field, place, curve,
point, basis and instance binders as the definitions. J ranges over exactly the
names on each row. They follow by unfolding.

| Comparison | J |
|---|---|
| `F.J E L ↔ G.J E L` | `HasMeromorphicContinuation` |
| `F.J E v = G.J E v`, `F.J E = G.J E` respectively | `minimalDiscriminantExponent`, `minimalDiscriminant` |
| `F.J V x = G.J V x` | `realPeriodIntegrand`, `complexPeriodIntegrand` over the matching archimedean field |
| `F.J V = G.J V` | `realPeriod`, `complexPeriod`, `period` |
| `F.J P = G.J P` | `canonicalHeight` on a point and `neronTateMatrix` on a family of points |
| `F.J P Q = G.J P Q` | `neronTatePairing` |
| `F.J V = G.J V` | `regulator` on an affine curve with the quotient finite-generation instance |
| `F.J K V = G.J K V` | `nonsingularReduction`, `tamagawaNumber` for a projective equation over the local ring |
| `F.J V = G.J V` | `tamagawaProduct` on a projective curve |
| `F.J V = G.J V` | `galoisRepresentation`, `tateShafarevich` on an affine curve, after unfolding the coefficient representation |
| `F.WeakBSD V ↔ G.WeakBSD V` | `WeakBSD` |
| `F.bsdQuotient V = G.bsdQuotient V` | `bsdQuotient` with finite generation supplied by Mordell–Weil |

The Gram matrix here is written entrywise. `Matrix.gram_apply` gives the same
entry if unfolding is unavailable. The Galois representation uses the same discrete
topology and coordinate action in both copies. The local instances giving that
topology are identical. Proof fields are immaterial. At V = E.toAffine the
comparisons of weak BSD, Ш and the quotient were tested against the extracted
definitions, as were the two products `period E` and `tamagawaProduct E.toProjective`.

**One binder changes.** For `F.StrongBSD E.toAffine ↔ G.StrongBSD E.toAffine`,
strip the witness of finite generation modulo torsion in the forward direction.
In reverse use `⟨inferInstance, h⟩` with Tau Ceti's existing
`WeierstrassCurve.Affine.moduleFinite_point_of_numberField` and the quotient
instance in scope. Both directions passed in the isolated check. The witness is
part of the conclusion. No family parameter or assumption was added.

**Existing substantive identifications.** After the F-to-G comparisons, apply
the following results in [InvariantsBridge](../BSDBridge/InvariantsBridge.lean)
and [ShaBridge](../BSDBridge/ShaBridge.lean).

```text
B.period_eq_minimalRealPeriod E :
  G.period E = E.minimalRealPeriod
B.tamagawaProduct_eq E :
  G.tamagawaProduct E.toProjective = E.tamagawaProduct (R := ℤ)
B.tateShafarevichEquivSha E :
  G.tateShafarevich E.toAffine ≃+ E.sha
B.finite_tateShafarevich_iff_finite_sha E :
  Finite (G.tateShafarevich E.toAffine) ↔ Finite E.sha
B.natCard_tateShafarevich_eq_natCard_sha E :
  Nat.card (G.tateShafarevich E.toAffine) = Nat.card E.sha
```

The period is the full minimal real period. The cohomology groups on the two
sides of the equivalence use different closures and different cohomology APIs.
Use the equivalence for the *inputs* in Sources. The conclusions of Headline
already use G. The numerical comparisons need no choice of an isomorphism
between the two Ш groups beyond the existing results.

## Reduction, Frobenius and the residual action

Unfold `C.place p = X.place p` and `C.localRing p = X.localRing p`. The local
algebra is the only data-carrying localization instance. It specializes the same
`IsLocalization.localizationAlgebraOfSubmonoidLe` as
`Localization.AtPrime.algebraOfIsFractionRing`. Expose the latter on the proof
side with `import all TauCeti.RingTheory.Localization.AtPrime.FractionRing`.
The DVR, scalar tower and fraction field instances agree by proof irrelevance.
The following are the new local comparisons.

```text
C.GoodAt E p           ↔ X.GoodAt E p
C.MultiplicativeAt E p ↔ X.MultiplicativeAt E p
C.AdditiveAt E p       ↔ X.AdditiveAt E p
C.ap E p               = X.ap E p
C.OrdinaryAt E p       ↔ X.OrdinaryAt E p
C.minimalDiscVal E p   = X.minimalDiscVal E p
C.Semistable E         ↔ WeierstrassCurve.IsSemistable ℤ E
C.RhoBarSurjective E p ↔ TauTrack.Kolyvagin.RhoBarSurjective E p
```

Unfold the first three predicates. Use the trace equality and `GoodAt` for the
ordinary test. For `ap`, the local finite residue field instance in
[Vocabulary](../External/Vocabulary.lean) may be out of scope. Its construction
is `Finite.of_equiv` from the inverse of the localization residue equivalence
to `ZMod p`. The count includes infinity and even a singular solution on a bad
fibre. Use `ap = 0` exactly where Sources does, including at 3.
The Challenge's additive valuation is defined on all equations by `ENat.toNat`.
Only use its comparison on elliptic curves, where the valuation is finite.
The semistability comparison uses the existing `isSemistable_iff`.

### Tested proof fragments for the Solution

The following private declarations passed together with the Challenge definitions
in scope, standard Tau Ceti imports from the inventory and the two `import all`
lines above. They also show the precise transport from `torsionPoints` to
`TorsionCoeff`. The last right-hand side is the body of the workshop's
`RhoBarSurjective`. Conjugate each automorphism by the restricted equivalence.
No choice of basis for E[p] or additional image hypothesis is needed.

```lean
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) [Fact p.Prime]

omit [E.IsElliptic] in
private theorem twist_check (t n : ℚ) : twist E t n = E.quadraticTwistOf t n := by rfl

private theorem semistable_check : Semistable E ↔ IsSemistable ℤ E := by
  rw [isSemistable_iff]
  rfl

private theorem val_check : minimalDiscVal E p = E.localMinimalDiscriminantValuation (localRing p) := by
  have h := E.localMinimalDiscriminantValuation_eq_addVal (localRing p)
  simpa only [minimalDiscVal, ENat.toNat_natCast] using (congrArg ENat.toNat h).symm

omit [E.IsElliptic] in
private theorem ap_check [Finite (ResidueField (localRing p))] :
    ap E p = ((E.minimal (localRing p)).reduction (localRing p)).frobeniusTrace := by
  rw [frobeniusTrace_def, pointCount_def]
  rfl

omit [E.IsElliptic] in
private theorem continuation_check (F : ℂ → ℂ) :
    Entire E F ↔ LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F Set.univ := by
  constructor
  · rintro ⟨a, ⟨s,h⟩, e⟩
    exact ⟨isOpen_univ, isPreconnected_univ, a, ⟨s, Set.mem_univ s, h⟩, fun {s} _ hs => e s hs⟩
  · rintro ⟨_, _, a, ⟨s,_,h⟩, e⟩
    exact ⟨a, ⟨s,h⟩, fun s hs => e (Set.mem_univ s) hs⟩

private theorem fg_check :
    Module.Finite ℤ (E.toAffine.Point ⧸ Submodule.torsion ℤ E.toAffine.Point) := by infer_instance

open scoped Classical in
private def torsionEquiv : torsionPoints E p ≃+ E.TorsionCoeff p where
  toFun P := ⟨E.pointCoeffEquiv P.val, by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.property, map_zero]⟩
  invFun P := ⟨E.pointCoeffEquiv.symm P.val, by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.property, map_zero]⟩
  left_inv P := Subtype.ext (E.pointCoeffEquiv.symm_apply_apply _)
  right_inv P := Subtype.ext (E.pointCoeffEquiv.apply_symm_apply _)
  map_add' P Q := Subtype.ext (E.pointCoeffEquiv.map_add _ _)

open scoped Classical in
omit [E.IsElliptic] [Fact p.Prime] in
private theorem rho_check : RhoBarSurjective E p ↔
    ∀ A : E.TorsionCoeff p ≃+ E.TorsionCoeff p,
      ∃ σ : TauCeti.AbsoluteGaloisGroup ℚ, ∀ P : E.TorsionCoeff p, σ • P = A P := by
  let e := torsionEquiv E p
  constructor
  · intro h A
    obtain ⟨σ, hσ⟩ := h ((e.trans A).trans e.symm)
    refine ⟨σ, fun P => ?_⟩
    obtain ⟨Q,rfl⟩ := e.surjective P
    apply Subtype.ext
    rw [E.coe_smul_torsionCoeff]
    change σ • E.pointCoeffEquiv Q.val = (A (e Q)).val
    rw [E.smul_pointCoeffEquiv, hσ Q]
    exact congrArg Subtype.val (e.apply_symm_apply (A (e Q)))
  · intro h A
    obtain ⟨σ, hσ⟩ := h ((e.symm.trans A).trans e)
    refine ⟨σ, fun P => ?_⟩
    have H : σ • e P = e (A P) := by simpa using hσ (e P)
    apply E.pointCoeffEquiv.injective
    rw [← E.smul_pointCoeffEquiv]
    exact (E.coe_smul_torsionCoeff σ (e P)).symm.trans (congrArg Subtype.val H)
```

## Assemble the predicates and results

Each row below is a new equivalence. Start with the local comparisons and
the period, continuation and Ш identifications above. All arguments are
arbitrary within the binders of [Sources](../External/Sources.lean).

| Required lemma | Construction |
|---|---|
| `(F 1).re / BSDFamilies.FormalConjectures.period E = TauTrack.Corners.InertTwists.centralRatio E F` for a function F | Unfold the right side and rewrite the period |
| `C.CentralValue E r ↔ X.CentralValue E r` | Transport the existence and the universal clause for continuations separately |
| `C.torsionOrder E = X.torsionOrder E` | Unfold the same rational torsion subgroup |
| `C.UpperAt E p r ↔ X.UpperAt E p r` | Rewrite Ш cardinality, Tamagawa product and torsion order |
| `C.FormulaAt E p r ↔ X.FormulaAt E p r` | Same rewrites without a torsion term |
| `C.FormulaTorsionAt E p r ↔ X.FormulaTorsionAt E p r` | Same rewrites with twice the torsion valuation |
| `C.RamifiedMultiplicative E p ↔ X.RamifiedMultiplicative E p` | Keep the witness ℓ, transport reduction and valuation |
| `C.TwistBy E W D ↔ X.TwistBy E W D` | Rebuild the three fields using the same integral witnesses and model equality |
| `C.KatoBound ↔ X.KatoBound` | Rewrite central value, finiteness, additive test, residual image and upper inequality |
| `C.OrdinaryFormula ↔ X.OrdinaryFormula` | Rewrite ordinary and ramification tests, image, central value, finiteness and formula |
| `C.SupersingularFormula ↔ X.SupersingularFormula` | Rewrite semistability, goodness, trace, twist, goodness for all divisors of D, central value, finiteness and formula |
| `C.AdditiveTwistFormula ↔ X.AdditiveTwistFormula` | As above with ordinarity of E, residual image of W and the formula with torsion |
| `C.Cited ↔ X.Cited` | Transport the four fields individually |
| `C.Unconditional W b ↔ X.Unconditional W b` | Rebuild eight fields for b : ℕ. Only continuation, period and BSD definitions require transport |
| `C.UnderCited N W b ↔ X.UnderCited N W b` | Rebuild four fields for N b : ℕ, using the strong BSD comparison twice |

Finally apply the identically suffixed theorem in `TauTrack.External` for every
name in [comparator.json](comparator.json). The inputs need the forward
directions, the outputs the reverse directions. In `cited17_of_ordinary`
also transport the separate ordinarity argument. For the three members use
only their displayed two or three input conversions. No global `Cited`
witness is available there. These steps translate the assumptions, leaving
the truth of each literature proposition a separate mathematical question.
