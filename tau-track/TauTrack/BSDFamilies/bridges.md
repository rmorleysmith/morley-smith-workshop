# Comparison lemmas for the four twist families

[Solution](Solution.lean) applies all twelve results of
[Headline](../External/Headline.lean). This page indexes the Lean proofs of the
comparisons, including those that require more than unfolding. The
[clean comparison](checks.md#clean-comparison) covers all eight modules and
all twelve targets. The [earlier checks](checks.md#what-was-built) document
the temporary setup used before the module port.

[Definitions](Definitions.lean) repeats the independent vocabulary in
[Challenge](Challenge.lean), ending with `UnderCited`. The Solution has no import
path to the Challenge. A change to a definition should be mirrored in Definitions
and checked at its named lemma below before changing a downstream proof.
[Discriminants](Discriminants.lean) proves the integer-to-rational cast
identity and the three numerical identities that the Challenge uses in
ellipticity witnesses. These four proofs appear in the theorem types.
The [verification record](checks.md) explains how Lean names them and
checks the four public helpers used in the Galois action on geometric points.

## Notation

The tables use C for `BSDFamilies`, X for `TauTrack.External`, F for
`BSDFamilies.FormalConjectures` and G for `TauTrack.BSDBridge.FormalConjectures`.
All the entry's comparison declarations are in `BSDFamilies.Bridge`.
E and W are equations over ℚ, with ellipticity whenever required. The general
bridges have no assumptions about conductors or inertness. The
[inventory](inventory.md) gives defining modules and dependency counts.

## Models, continuations and local arithmetic

[LocalBridges](LocalBridges.lean) proves the comparisons to Tau Ceti.
[Bridges](Bridges.lean) then identifies the specific workshop predicates.
These declarations supersede the preliminary standalone checks.

| Lemma | Comparison | Proof |
|---|---|---|
| `twist_eq` | `C.twist E t n = E.quadraticTwistOf t n` | All five coefficients agree by reduction for arbitrary rational parameters. |
| `entire_iff` | `C.Entire E F ↔ LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F Set.univ` | Restore openness, preconnectedness and membership in the whole plane. The witness to the right of the abscissa and all agreement conditions are retained. |
| `place_eq`, `localRing_eq` | `C.place p = X.place p`, `C.localRing p = X.localRing p` | Same nonzero prime and localization. The inclusion into ℚ uses the same localization algebra. |
| `good_iff`, `multiplicative_iff`, `additive_iff` | `C.J E p ↔ X.J E p` for `GoodAt`, `MultiplicativeAt`, `AdditiveAt` | Identical Mathlib tests on the minimal model. |
| `ap_eq_frobeniusTrace`, `ap_eq` | `C.ap E p = X.ap E p` | Construct finiteness of the residue field via its equivalence with ℤ/p. Use `frobeniusTrace_def` and `pointCount_def`. Count infinity and all affine solutions, even on a singular fibre. |
| `ordinary_iff` | `C.OrdinaryAt E p ↔ X.OrdinaryAt E p` | Rewrite goodness and the trace. The supersingular input separately uses trace zero, including at 3. |
| `discVal_eq`, `minimalDiscVal_eq` | `C.minimalDiscVal E p = X.minimalDiscVal E p` | Apply `ENat.toNat` to `localMinimalDiscriminantValuation_eq_addVal`. The discriminant is nonzero on an elliptic equation. |
| `semistable_iff` | `C.Semistable E ↔ WeierstrassCurve.IsSemistable ℤ E` | Apply `isSemistable_iff` at all finite places. |
| `torsionEquiv`, `rho_iff_coeff`, `rho_iff` | `C.RhoBarSurjective E p ↔ TauTrack.Kolyvagin.RhoBarSurjective E p` | Restrict the point equivalence to the subgroup killed by p and transport the Galois action. |

The last step compares the same points over a separable closure, with and without
the discrete coefficient wrapper. Let e be `torsionEquiv E p`. For an automorphism
A on the coefficient module, apply the geometric hypothesis to
$e^{-1} A e$. The witness acts correctly on every coefficient point because e is
surjective and `smul_pointCoeffEquiv` intertwines the actions. Conjugating the
other way proves the converse. This avoids choosing an ordered basis of E[p].

## Period, Ш and strong BSD

The comparisons in [Bridges](Bridges.lean) first identify the copies of
[Statements](../BSDBridge/Statements.lean). The following equalities hold by
unfolding on the indicated arguments. Both copies use Mathlib's Hasse–Weil
coefficients and series.

| Lemma | Compared expressions |
|---|---|
| `meromorphic_iff` | `F.HasMeromorphicContinuation E L ↔ G.HasMeromorphicContinuation E L` on the half-plane Re(s) > 3/2 |
| `weakBSD_iff` | `F.WeakBSD E.toAffine ↔ G.WeakBSD E.toAffine` |
| `period_eq_library` | `F.period E = G.period E`, including the two minimal discriminant definitions and both archimedean integrals and integrands |
| `tamagawa_eq_library` | `F.tamagawaProduct E.toProjective = G.tamagawaProduct E.toProjective`, including nonsingular reduction and its number of translates |
| `shaCard_eq_library` | `Nat.card (F.tateShafarevich E.toAffine) = Nat.card (G.tateShafarevich E.toAffine)` |
| `shaFinite_iff_library` | `Finite (F.tateShafarevich E.toAffine) ↔ Finite (G.tateShafarevich E.toAffine)` |
| `regulator_eq` | `F.regulator E.toAffine = G.regulator E.toAffine`, including the canonical height, polarization and entrywise Gram matrix |
| `quotient_eq` | `F.bsdQuotient E.toAffine = G.bsdQuotient E.toAffine` for the same curve with the quotient finite-generation instance |

The two copies of the global-to-local kernel use the same discrete geometric
representation over the algebraic closure and the same two families of
completions. The **arithmetic inputs** use a second construction over the
separable closure. Converting them requires the following existing results
of [InvariantsBridge](../BSDBridge/InvariantsBridge.lean) and
[ShaBridge](../BSDBridge/ShaBridge.lean) in `TauTrack.BSDBridge`.

| Entry lemma | Target | Existing library result |
|---|---|---|
| `period_eq` | `F.period E = E.minimalRealPeriod` | `period_eq_minimalRealPeriod` |
| `tamagawa_eq` | `F.tamagawaProduct E.toProjective = E.tamagawaProduct (R := ℤ)` | `tamagawaProduct_eq` |
| `shaCard_eq` | `Nat.card (F.tateShafarevich E.toAffine) = Nat.card E.sha` | `natCard_tateShafarevich_eq_natCard_sha` |
| `shaFinite_iff` | `Finite (F.tateShafarevich E.toAffine) ↔ Finite E.sha` | `finite_tateShafarevich_iff_finite_sha` |

Both results for Ш come from `tateShafarevichEquivSha`. No identification
of the two cohomology types by definitional equality is needed.

The final comparison `strongBSD_iff` proves
`F.StrongBSD E.toAffine ↔ G.StrongBSD E.toAffine`. In one direction it removes
the explicit witness of finite generation modulo torsion. In the other,
`finite_free_quotient` supplies it via Tau Ceti's Mordell–Weil instance
`WeierstrassCurve.Affine.moduleFinite_point_of_numberField` and the quotient
instance. The proof transports the **same** meromorphic continuation, order,
finiteness and complex leading coefficient. The real quotient equality is
mapped to ℂ by `congrArg Complex.ofReal`.

## Base curves and amplitudes

The final section of [Bridges](Bridges.lean) gives these equation equalities.

| Lemma | Library right side |
|---|---|
| `E17_eq` | `TauTrack.BSDLadder.Level17.E17Q` |
| `E73_eq` | `TauTrack.Level73.E73Q` |
| `E89_eq` | `TauTrack.Level89.E89Q` |
| `E113_eq` | `TauTrack.Level113.E113Q` |

All four proofs are `rfl`. The last two reduce the last coefficients
$4k+1$ at k = 1 and −2 to 5 and −7. The lemmas `tf_eq` and `ternSet_eq`
identify the form and its integral level set with the definitions in
`TauTrack.Siegel.LatticeCholesky`. For each N in 17, 73, 89, 113 the following
are whole-function equalities by `rfl`, without a restriction on D.

| Lemma pattern | Equality |
|---|---|
| `gramN_eq` | `C.gramN = TauTrack.TernarySplit.QN.SN` |
| `psiN_eq` | `C.psiN_0 = TauTrack.TernarySplit.QN.psiN_0` |
| `embN_eq` | `C.embN = TauTrack.GrossPrime.QN.embN` |
| `ampN_eq` | `C.ampN = TauTrack.Corners.ShaAmplitude.LevelN.ampN` |

Thus the matrices, order, signs, multiplicities, and evaluation at −D agree
before dividing the amplitude by two in ℤ and taking its natural absolute value.

## Input and output transport

[Inputs](Inputs.lean) supplies the following general equivalences. A lemma for
a named predicate J compares `C.J` with `X.J` on all arguments of
[Sources](../External/Sources.lean).

| Lemma | Predicate or quantity | Ingredients |
|---|---|---|
| `ratio_eq` | Real central ratio equals `TauTrack.Corners.InertTwists.centralRatio E F` | Full minimal period |
| `centralValue_iff` | `CentralValue` | Existence and universal continuation clauses, ratio |
| `torsionOrder_eq` | `torsionOrder` | Identical rational torsion subgroup |
| `upperAt_iff`, `formulaAt_iff`, `formulaTorsionAt_iff` | `UpperAt`, `FormulaAt`, `FormulaTorsionAt` | Rewrite group order, Tamagawa product and torsion where present |
| `ramified_iff` | `RamifiedMultiplicative` | Keep the witness prime, transport the reduction and valuation |
| `twistBy_iff` | `TwistBy` | Keep the same integral t,n, discriminant and equation |
| `kato_iff` | `KatoBound` | Central value, finiteness, additive test, residual image and upper bound |
| `ordinaryFormula_iff` | `OrdinaryFormula` | Ordinary and ramification tests, image, central value, finiteness and formula |
| `supersingularFormula_iff` | `SupersingularFormula` | Semistability, trace zero, goodness, twist, all divisors of D, central value, finiteness and formula |
| `additiveTwistFormula_iff` | `AdditiveTwistFormula` | Ordinarity on E, image on W, twist and divisor conditions, central value, finiteness and formula with torsion |
| `cited_iff` | `Cited` | Rebuild the four fields in both directions |

[Results](Results.lean) proves `central_iff`, `member_iff`, `unconditional_iff`
and `underCited_iff`. The last two rebuild all eight and four fields respectively.
The helpers `of_unconditional`, `of_underCited` and `of_member` transport these
statements along the model and numerical equalities, with proof irrelevance
for the ellipticity witnesses.

[Solution](Solution.lean) uses `cited_iff.mp` only in the five family results
under all four inputs. The general ordinary variant at 17 also uses
`ordinary_iff`. Each of the three named members uses the two or three indicated
individual conversions. These are implications from precisely the written
hypotheses. The truth of the four cited arithmetic propositions remains external.
