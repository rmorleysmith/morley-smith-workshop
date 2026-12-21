# Where the statements come from

The [Challenge](Challenge.lean) reaches **3,421 Mathlib sources, zero Tau Ceti sources and
zero other TauTrack sources**. Its only project file is itself. [Headline](../External/Headline.lean)
reaches 5,417 Tau Ceti, 1,957 TauTrack and 8,729 Mathlib files including itself.
[Solution](Solution.lean) reaches 5,417 Tau Ceti, 1,964 TauTrack and 8,729 Mathlib
files including itself. The Challenge adds just one TauTrack file to the combined
build, giving 1,965 as recorded in the [clean run](../../replay-check/README.md#clean-checkouts).

The Headline and Solution totals each include all 100 gate modules under
`TauTrack/BuildOrder`. These modules declare nothing. Their private imports
set the build order and can bring further dependencies into individual rows.

The table counts distinct sources recursively **including the named module**. Count a
shared dependency once per row. The rows overlap and cannot be added. A dotted name
maps to a path with slashes and suffix `.lean` under the package root.

These are source-build counts. Lean's environment with the Challenge imports reported
3,356 loaded Mathlib modules. The additional 65 in the graph are reached through
non-public imports. Building files from source needs the full graph. Counts exclude
Lean core and packages outside these three namespaces. The script below uses the
package pins of the selected Lean project. See [bridges](bridges.md) for which
definitions can be compared by unfolding.

## Results and arithmetic inputs

| Defining module | Data | Tau Ceti | TauTrack | Mathlib |
|---|---|---:|---:|---:|
| `TauTrack.BSDFamilies.Challenge` | Statement vocabulary and 12 targets in `BSDFamilies` | 0 | 1 | 3421 |
| `TauTrack.External.Headline` | `Unconditional`, `UnderCited`, 12 targets including both variants at 17 | 5417 | 1957 | 8729 |
| `TauTrack.External.Sources` | `CentralValue`, `torsionOrder`, `UpperAt`, `FormulaAt`, `FormulaTorsionAt`, `RamifiedMultiplicative`, `TwistBy`, `KatoBound`, `OrdinaryFormula`, `SupersingularFormula`, `AdditiveTwistFormula`, `Cited` | 5403 | 1525 | 8729 |
| `TauTrack.External.Vocabulary` | `place`, `localRing`, `GoodAt`, `ap`, `OrdinaryAt`, `MultiplicativeAt`, `AdditiveAt`, `minimalDiscVal`. Also `SupersingularAt` and `SplitMultiplicativeAt`, unused in the signatures | 692 | 3 | 3880 |
| `TauTrack.Corners.InertTwists.GrossCentral` | `centralRatio`, `GrossCentral` | 5402 | 1523 | 8729 |
| `TauTrack.Corners.InertTwists.OddBSD` | `predicted` and `FamilyData` in the proof. The headline uses `(ampN (−q) / 2).natAbs` inline | 5402 | 1503 | 8729 |
| `TauTrack.Kolyvagin.RhoBar` | `RhoBarSurjective` | 596 | 2 | 3826 |
| `TauTrack.Corners.InertTwists.TwistModels` | `twist_elliptic` supplies the instance in the theorem types | 5379 | 1048 | 8729 |

## Equations and integral counts

| Defining module | Data | Tau Ceti | TauTrack | Mathlib |
|---|---|---:|---:|---:|
| `TauTrack.BSDLadder.Curve17a1` | `curve17a1`, `E17Q` | 3608 | 559 | 8729 |
| `TauTrack.Level73.Modularity73` | `curve73a1`, `E73Q` | 3610 | 581 | 8729 |
| `TauTrack.NeumannSetzer.Descent` | `nsCurve1 k`, `nsE1 k` with k = 1 and −2 | 5379 | 1041 | 8729 |
| `TauTrack.Level89.Modularity89` | `E89Q` for 89b1 | 5379 | 1053 | 8729 |
| `TauTrack.Level113.Modularity113` | `E113Q` for 113a1 | 5379 | 1053 | 8729 |
| `TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic` | `WeierstrassCurve.quadraticTwistOf` | 59 | 0 | 3049 |
| `TauTrack.Siegel.LatticeCholesky` | `tf`, `ternSet` | 582 | 26 | 8729 |
| `TauTrack.TernarySplit.Q17Orders` | S17_0 through S17_1 and ordered vector S17 | 4326 | 740 | 8729 |
| `TauTrack.TernarySplit.Q17Eigen` | psi17_0, signed weights | 4327 | 767 | 8729 |
| `TauTrack.GrossPrime.Q17Gross` | emb17, integral representation counts | 4327 | 774 | 8729 |
| `TauTrack.Corners.ShaAmplitude.Package1719` | amp17, weighted sum | 5389 | 1207 | 8729 |
| `TauTrack.TernarySplit.Q73Orders` | S73_0 through S73_5 and ordered vector S73 | 4326 | 740 | 8729 |
| `TauTrack.TernarySplit.Q73Eigen` | psi73_0, signed weights | 4327 | 762 | 8729 |
| `TauTrack.GrossPrime.Q73Gross` | emb73, integral representation counts | 4327 | 770 | 8729 |
| `TauTrack.Corners.ShaAmplitude.Package73` | amp73, weighted sum | 5393 | 1260 | 8729 |
| `TauTrack.TernarySplit.Q89Orders` | S89_0 through S89_7 and ordered vector S89 | 4326 | 740 | 8729 |
| `TauTrack.TernarySplit.Q89Eigen` | psi89_0, signed weights | 4327 | 764 | 8729 |
| `TauTrack.GrossPrime.Q89Gross` | emb89, integral representation counts | 4327 | 777 | 8729 |
| `TauTrack.Corners.ShaAmplitude.Package89` | amp89, weighted sum | 5398 | 1280 | 8729 |
| `TauTrack.TernarySplit.Q113Orders` | S113_0 through S113_9 and ordered vector S113 | 4326 | 740 | 8729 |
| `TauTrack.TernarySplit.Q113Eigen` | psi113_0, signed weights | 4327 | 768 | 8729 |
| `TauTrack.GrossPrime.Q113Gross` | emb113, integral representation counts | 4327 | 783 | 8729 |
| `TauTrack.Corners.ShaAmplitude.Package113` | amp113, weighted sum | 5398 | 1287 | 8729 |

## Continuation, BSD and the arithmetic conventions

| Defining module | Data | Tau Ceti | TauTrack | Mathlib |
|---|---|---:|---:|---:|
| `TauTrack.BSDBridge.Statements` | `FormalConjectures` definitions listed below, including the period, regulator, local indices, Ш and both BSD statements | 121 | 1 | 3724 |
| `TauTrack.BSDBridge.InvariantsBridge` | Period and Tamagawa comparison theorems | 1547 | 2 | 4530 |
| `TauTrack.BSDBridge.ShaBridge` | `tateShafarevichEquivSha` and its cardinality and finiteness consequences | 1366 | 4 | 4390 |
| `TauCeti.NumberTheory.LSeries.Continuation` | `LSeries.IsContinuationOn` | 3 | 0 | 2624 |
| `TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic` | `TauCeti.AbsoluteGaloisGroup` over a separable closure | 17 | 0 | 2279 |
| `TauCeti.RingTheory.Localization.AtPrime.FractionRing` | `algebraOfIsFractionRing`, `isScalarTower_of_isFractionRing`, `isFractionRing` | 1 | 0 | 1304 |
| `TauCeti.RingTheory.DedekindDomain.Localization.AtPrime` | `isDiscreteValuationRing_localizationAtPrime` | 2 | 0 | 2273 |
| `TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.RealPeriod` | `minimalRealPeriod` | 293 | 0 | 3841 |
| `TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Valuation` | `localMinimalDiscriminantValuation` | 53 | 0 | 3058 |
| `TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Semistable` | `IsSemistable` | 48 | 0 | 3057 |
| `TauCeti.AlgebraicGeometry.EllipticCurve.PointCount` | `pointCount`, `frobeniusTrace` | 3 | 0 | 1778 |
| `TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated` | `moduleFinite_point_of_numberField`, supplying the finite generation used by the BSD quotient | 121 | 0 | 3567 |
| `TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients` | `PointCoeff`, `pointCoeffEquiv`, `TorsionCoeff` and their Galois actions | 567 | 0 | 3777 |
| `TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.NumberField` | `WeierstrassCurve.sha` | 1336 | 0 | 4296 |
| `TauCeti.AlgebraicGeometry.EllipticCurve.Tamagawa.Product` | `tamagawaNumberAt`, `WeierstrassCurve.tamagawaProduct` | 509 | 0 | 3770 |
| `TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Reduced` | `reducedMinimalModel` over ℤ | 67 | 0 | 3186 |
| `TauCeti.AlgebraicGeometry.EllipticCurve.RealPeriod.Basic` | `realPeriodLIntegral` and `realPeriod` of a real equation | 229 | 0 | 3709 |
| `TauCeti.AlgebraicGeometry.EllipticCurve.Tamagawa.Local` | `tamagawaNumber` over the completed field | 474 | 0 | 3745 |
| `TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Basic` | `shafarevichTateGroup` for a family of localizations | 598 | 0 | 3826 |
| `TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree` | `H1` for the continuous Galois action | 22 | 0 | 2544 |
| `TauCeti.NumberTheory.NumberField.Global.Places.Completion` | `Place.Completion` for the number field definition of Ш | 12 | 0 | 3256 |
| `TauCeti.Topology.Algebra.GroupAction.ForcedDiscrete` | `ForcedDiscrete` used in the coefficient module | 2 | 0 | 818 |

## Mathlib definitions used directly or inside the wrappers

| Defining module | Data | Tau Ceti | TauTrack | Mathlib |
|---|---|---:|---:|---:|
| `Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass` | `WeierstrassCurve`, coefficients, `baseChange`, `Δ`, `IsElliptic` | 0 | 0 | 1299 |
| `Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic` | `toAffine`, `Equation`, `Nonsingular` | 0 | 0 | 1687 |
| `Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point` | `Affine.Point`, `Affine.Point.map` | 0 | 0 | 1778 |
| `Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point` | `Projective.Point` and its group law | 0 | 0 | 1782 |
| `Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic` | `Ψ₂Sq` for the archimedean integrals | 0 | 0 | 1784 |
| `Mathlib.AlgebraicGeometry.EllipticCurve.Reduction` | `minimal`, `integralModel`, `reduction`, `HasGoodReduction`, `HasMultiplicativeReduction`, `HasAdditiveReduction` | 0 | 0 | 2072 |
| `Mathlib.AlgebraicGeometry.EllipticCurve.LFunction` | `localEulerFactor`, Hasse–Weil coefficients `LFunction` and their `WeierstrassCurve.LSeries` | 0 | 0 | 3277 |
| `Mathlib.NumberTheory.LSeries.Basic` | `LSeries` for coefficient functions | 0 | 0 | 2182 |
| `Mathlib.NumberTheory.LSeries.Convergence` | `LSeries.abscissaOfAbsConv` | 0 | 0 | 2183 |
| `Mathlib.Analysis.Meromorphic.Order` | `meromorphicOrderAt` | 0 | 0 | 1907 |
| `Mathlib.Analysis.Meromorphic.TrailingCoefficient` | `meromorphicTrailingCoeffAt` | 0 | 0 | 1908 |
| `Mathlib.NumberTheory.Height.EllipticCurve` | `Affine.Point.naiveHeight` | 0 | 0 | 2218 |
| `Mathlib.NumberTheory.Height.NumberField` | Number field `Height.AdmissibleAbsValues` instance | 0 | 0 | 3258 |
| `Mathlib.NumberTheory.NumberField.Discriminant.Defs` | `NumberField.discr` | 0 | 0 | 1855 |
| `Mathlib.Analysis.InnerProductSpace.GramMatrix` | `Matrix.gram` in the library regulator, written entrywise here | 0 | 0 | 2527 |
| `Mathlib.LinearAlgebra.Dimension.Free` | `Module.finBasis` | 0 | 0 | 1267 |
| `Mathlib.LinearAlgebra.Dimension.Finrank` | `Module.finrank` | 0 | 0 | 998 |
| `Mathlib.GroupTheory.Torsion` | `AddCommGroup.torsion` | 0 | 0 | 1267 |
| `Mathlib.Algebra.Module.Torsion.Basic` | `Submodule.torsion`, `AddSubgroup.torsionBy` | 0 | 0 | 1333 |
| `Mathlib.FieldTheory.AbsoluteGaloisGroup` | `Field.absoluteGaloisGroup` over the algebraic closure | 0 | 0 | 1907 |
| `Mathlib.FieldTheory.IsSepClosed` | `SeparableClosure` for the residual representation | 0 | 0 | 1800 |
| `Mathlib.RepresentationTheory.Homological.ContCohomology.Basic` | `continuousCohomology` | 0 | 0 | 1857 |
| `Mathlib.RepresentationTheory.Homological.ContCohomology.Sha` | `ContinuousCohomology.tateShafarevich` for one family of completions | 0 | 0 | 2216 |
| `Mathlib.NumberTheory.FundamentalDiscriminant` | `Int.IsFundamentalDiscr` | 0 | 0 | 919 |
| `Mathlib.NumberTheory.Padics.PadicVal.Basic` | `padicValRat` | 0 | 0 | 882 |
| `Mathlib.Data.Nat.Factorization.Defs` | `Nat.factorization` for vₚ of a natural | 0 | 0 | 746 |
| `Mathlib.RingTheory.DiscreteValuationRing.Basic` | `IsDiscreteValuationRing.addVal` | 0 | 0 | 1447 |
| `Mathlib.RingTheory.DedekindDomain.Dvr` | DVR structure at a nonzero prime of a Dedekind domain | 0 | 0 | 2030 |
| `Mathlib.RingTheory.Localization.LocalizationLocalization` | `localizationAlgebraOfSubmonoidLe`, the map to the fraction field | 0 | 0 | 1304 |
| `Mathlib.SetTheory.Cardinal.Finite` | `Nat.card` on groups | 0 | 0 | 695 |
| `Mathlib.Data.Set.Card` | `Set.ncard` on representation sets | 0 | 0 | 697 |
| `Mathlib.Algebra.Group.Even` | `IsSquare` in the inertness test | 0 | 0 | 159 |
| `Mathlib.Analysis.Analytic.Basic` | `AnalyticOnNhd` | 0 | 0 | 1698 |
| `Mathlib.Analysis.Meromorphic.Basic` | `Meromorphic` | 0 | 0 | 1905 |
| `Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion` | `adicCompletion`, `adicCompletionIntegers` | 0 | 0 | 2272 |
| `Mathlib.NumberTheory.NumberField.Completion.InfinitePlace` | `InfinitePlace.Completion` | 0 | 0 | 2827 |
| `Mathlib.Algebra.BigOperators.Finprod` | `finprod` in the minimal discriminant and Tamagawa product | 0 | 0 | 708 |
| `Mathlib.Data.ZMod.Defs` | `ZMod` for the nonsquare condition | 0 | 0 | 464 |
| `Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas` | `HeightOneSpectrum`, `HeightOneSpectrum.ofPrime` | 0 | 0 | 1693 |
| `Mathlib.RingTheory.Localization.AtPrime.Basic` | `Localization.AtPrime` | 0 | 0 | 1303 |
| `Mathlib.RingTheory.LocalRing.ResidueField.Defs` | `IsLocalRing.ResidueField` | 0 | 0 | 1165 |
| `Mathlib.RingTheory.Ideal.Norm.AbsNorm` | `Ideal.absNorm` in the period correction | 0 | 0 | 1805 |
| `Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure` | `AlgebraicClosure` in the geometric module for Ш | 0 | 0 | 1754 |
| `Mathlib.NumberTheory.NumberField.InfinitePlace.Basic` | `InfinitePlace.IsReal` for the archimedean product | 0 | 0 | 2825 |
| `Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic` | `toProjective`, homogeneous equation and nonsingularity | 0 | 0 | 1689 |

## Definitions sharing one file

[Statements.lean](../BSDBridge/Statements.lean) puts these in
`TauTrack.BSDBridge.FormalConjectures`. Every item has the closure given by its one row.

* `HasMeromorphicContinuation` is agreement on Re(s) > 3/2 and meromorphy everywhere.
  The separate entire continuation in `Headline` comes from Tau Ceti.
* `minimalDiscriminantExponent`, `minimalDiscriminant`, `realPeriodIntegrand`, `realPeriod`,
  `complexPeriodIntegrand`, `complexPeriod` and `period` implement scaling to minimal equations.
* `canonicalHeight`, `neronTatePairing`, `neronTateMatrix` and `regulator` implement the
  absolute determinant of the height pairing.
* `nonsingularReduction`, `tamagawaNumber` and `tamagawaProduct` use translates over each
  completion. The cited formulas use the separate Tau Ceti product over ℤ.
* `galoisRepresentation` uses the discrete topology on geometric points.
  `tateShafarevich` intersects the two cohomological kernels. The cited formulas in
  the library use Tau Ceti's `sha` instead.
* `WeakBSD`, `bsdQuotient` and `StrongBSD` use these data. The two notions of
  continuation and the two constructions of Ш have distinct roles.

In [Challenge.lean](Challenge.lean), the same list lives in
`BSDFamilies.FormalConjectures`. Its surrounding namespace supplies the explicit
curves, `twist`, `tf`, `ternSet`, `gramN`, `psiN_0`, `embN`, `ampN`, `Entire`, the
local instances `localDVR`, `localAlgebra`, `localTower`, `localFraction`, `Semistable`,
`torsionPoints`, the local predicates, arithmetic propositions and family conclusions.
For each N the package containing `ampN` uses the namespace
`TauTrack.Corners.ShaAmplitude.LevelN`. At 17 the file suffix is 1719.

## Reproduce the counts

Run this Python 3 script from `tau-track/`. Set `PACKAGES` to the directory of
matching pinned checkouts if it differs from `.lake/packages`. It reads source
headers only, including private, public, meta and `import all` edges. No builds
or network access are needed.

```python
from pathlib import Path
import os, re, functools
roots = {"TauTrack": Path("TauTrack")}
for pkg, mod in (("TauCeti","TauCeti"), ("mathlib","Mathlib")):
    roots[mod] = Path(os.getenv("PACKAGES", ".lake/packages")) / pkg / mod

@functools.cache
def imports(name):
    top, *tail = name.split(".")
    path = roots[top].joinpath(*tail).with_suffix(".lean")
    result = []
    depth = 0
    for line in path.read_text().splitlines():
        while depth or "/-" in line or "--" in line:
            marker = re.search(r"/-|-/" if depth else r"/-|--", line)
            if not marker or marker[0] == "--":
                line = "" if depth else line[:marker.start()]
                break
            if not depth and line[:marker.start()].strip():
                line = line[:marker.start()]
                break
            depth += 1 if marker[0] == "/-" else -1
            line = line[marker.end():]
        line = line.strip()
        if not line or line in ("module","prelude"): continue
        m = re.fullmatch(r"(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?(\S+)", line)
        if not m:
            assert not re.match(r"(?:\w+\s+)*import\b",line), (name,line)
            break
        dep = m[1]
        if dep.partition(".")[0] in roots: result.append(dep)
    return result

def closure(*names):
    seen, todo = set(), list(names)
    while todo:
        n = todo.pop()
        if n not in seen:
            seen.add(n)
            todo.extend(imports(n))
    return seen

def size(*names):
    s = closure(*names)
    return tuple(sum(n.partition(".")[0] == k for n in s)
                 for k in ("TauCeti", "TauTrack", "Mathlib"))

for line in Path("TauTrack/BSDFamilies/inventory.md").read_text().splitlines():
    if not line.startswith("| `"): continue
    _, name, label, tc, tt, ml, _ = map(str.strip, line.split("|"))
    name = name.strip("`")
    counts = size(name)
    print(name, *counts)
    assert counts == tuple(map(int, (tc, tt, ml))), name
challenge = "TauTrack.BSDFamilies.Challenge"
solution = "TauTrack.BSDFamilies.Solution"
print("Challenge imports alone", size(*imports(challenge)))
assert size(solution) == (5417, 1964, 8729)
assert size(challenge, solution) == (5417, 1965, 8729)
assert challenge not in closure(solution)
for root in ("TauTrack.External.Headline", solution):
    assert sum(n.startswith("TauTrack.BuildOrder.") for n in closure(root)) == 100
```
