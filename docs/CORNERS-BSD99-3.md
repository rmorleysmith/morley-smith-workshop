# Strong BSD for `E₉₉`, round three: the local conditions at 3 and 11

`E₉₉ : y² − 3y = x³ + 3x² − 9` (`Twists.Twist99.curve99`), of discriminant `−3⁶ · 11`, is
`11a3 ⊗ χ₋₃`. Round two supplied Kolyvagin's inputs over `K = ℚ(√−2)` for `p ∉ {2, 3, 5, 11}`,
except the Heegner system (`docs/CORNERS-BSD99-2.md`). This round proves the local condition at
the places above `3` and `11`. It now holds at every place of `K` for every odd prime `p`. With it:

- Kolyvagin's theorem for `E₉₉`, given a Heegner system, covers every prime `p ∉ {2, 5}`.
- The strong BSD formula for `E₉₉` reduces to two inputs: Heegner systems at the primes
  `p ∉ {2, 5}`, and `Ш(E₉₉/ℚ)[5] = 0`.

The Heegner system itself is not constructed. §4 records where the construction stops.

All files are in `tau-track/TauTrack/Corners/BSD99/`. There are 27 theorems, with no `sorry`,
`axiom` or `native_decide`. `#print axioms` on the 19 headline theorems gives only `propext`,
`Classical.choice` and `Quot.sound`. No theorem has a named hypothesis.

## 1. The `private` edit to `Heegner/Level11HeegnerSystem.lean`

Commit `b73ee7c0` removes `private` from 18 declarations and changes nothing else (18 lines):

- `embK`, `mapPointToC`, `mapPointToC_injective`, `complexConjQ`
- `heegnerTau`, `heegnerTau_one`
- `yHeegner`, `yHeegner_spec`, `mapPointToC_yHeegner`, `artin_smul_yHeegner`
- `natCard_ker_mapPic_mul`, `sum_pow_smul_yHeegner`
- `yAtLevel`, `trace_yAtLevel`, `frob_cong_yAtLevel`
- `tAtLevel`, `σ'AtLevel`, `conj_yAtLevel`

Each module was rebuilt in a separate call, under `MemoryMax=6G`:

| Module | Time | Peak | Note |
|---|---|---|---|
| `Heegner.Level11HeegnerSystem` | 67 s | 2.16 GB | |
| `Heegner.Level11HeegnerFields` | 4.7 s | 1.03 GB | |
| `BSDLadder.Velu11` | up to date | 0.23 GB | does not import the file |
| `Heegner.Level11BSDConsolidation` | 13 s | 1.96 GB | |
| `Index11.ShaEleven` | | 1.02 GB | also built `ShaInert` and `ShaAllPrimes` |
| `Index11.ShaAllPrimes` | up to date | 0.33 GB | |
| `Index11.ShaInertFields` | | 0.99 GB | also built `ShaInertNeg19` |

There was no name clash. `HeegnerBridge/Transport` and `HeegnerBridge/CMConj` define their own
`embK`, `mapPointToC` and `complexConjQ`, but in other namespaces, and neither opens the
namespace of `Level11HeegnerSystem`.

## 2. Results by module

### `NodeLang.lean`: Lang's lemma at a node

`exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_isNode`. Let `C` be a cubic over a finite field
`F` with a node, meaning a singular point whose tangent quadratic has nonzero discriminant. Let
`k / F` be finite of degree `n`, and let `π` be the `q`-power map on `C(k)`. Then every point
`a ∈ C_ns(k)` with `∑ π^i a = 0` has the form `π c − c`.

The tangent slopes need not lie in `F`. The proof works over `Ω = k̄`:

- The node parameter identifies `C_ns(Ω)` with `Ωˣ`.
- Frobenius either fixes the two slopes or swaps them. So `π` acts as `u ↦ u^q` (split node) or
  `u ↦ u^(−q)` (nonsplit node).
- In both cases `π − 1` is a nonzero power map, which is onto `Ωˣ`.
- If `π c − c = a` and the norm of `a` vanishes, then `π^n c = c`, so `c` is defined over `k`.

Before this file the corpus had only the split case (`Unramified/Node.lean`, Hilbert 90 for `kˣ`).

### `CuspLang.lean`: Lang's lemma at a cusp

`exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_isCusp` is the same statement when the tangent
discriminant is zero.

- The double root `α` is fixed by Frobenius.
- The cusp parameter `(x − x₀)/(y − y₀ − α(x − x₀))` identifies `C_ns(Ω)` with the additive group
  of `Ω`, and `π` acts on it as `t ↦ t^q`.
- `t ↦ t^q − t` is onto `Ω`: an Artin–Schreier polynomial has a root in `Ω`.

### `UnramifiedNode99.lean`: unramified descent at any singular reduction

Let `E` be minimal over a local field `L`, with singular reduction.

- `exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_residue`: the `E₀` norm-zero lemma of
  `Unramified/SplitNode.lean`, with the residue-field step taken as a hypothesis.
- `exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_isSingular` supplies that step at a node
  (split or not) or a cusp.
- `nonsingularReduction_baseChange_eq_top_of_le_one`: if `v(Δ_min) ≤ 1`, then `E₀(M) = E(M)` for
  every unramified `M / L`. The proof uses `localMinimalDiscriminantValuation_baseChange_of_isUnramified`
  and TauCeti's `nonsingularReduction_eq_top_of_Δ_notMem`.
- `isCoboundary₁_of_unramified_of_isSingular_of_nsmul_mem` and
  `DescentDatum.pointRes_classQ_eq_zero_of_unramified_of_nsmul_mem`: suppose that for each
  unramified `M`, some `m` prime to `p` satisfies `m • E(M) ⊆ E₀(M)`. Then unramified cocycles
  killed by `p` are coboundaries, and `classQ` restricts to zero.
- The `_of_le_one` versions take `m = 1`, for every `p`.

### `LocalEleven99.lean`: the places above 11, every `p`

- `not_sq_dvd_span_natCast_of_not_dvd_discr`: if `ℓ ∤ disc K`, then `w² ∤ (ℓ)` for every place `w`
  above `ℓ`. The proof goes through Mathlib's `not_dvd_discr_iff_forall_mem`,
  `Ideal.ramificationIdx_eq_one` and the count of normalized factors.
- `descentClassesVanishAt_of_le_one`: let `W / ℤ` have `Δ = ℓu` with `ℓ ∤ u`, a singular point
  modulo `ℓ`, and `ℓ ∤ disc K`. Then at every `w | ℓ`, `DescentClassesVanishAt (W⁄ℚ) p w` holds for
  every `p`.
- `descentClassesVanishAt_E99_of_eleven`: for `E₉₉` at 11 there is a nonsplit node at `(9, 7)`,
  `Δ = 11 · (−729)`, and the tangent discriminant is `120 ≡ 10`, a non-square mod 11.
- `descentClassesVanishAt_E99_of_ne_three`: the condition at every place for every prime `p ≠ 3`.
- `kolyvagin_E99_of_heegnerPoints_of_ne_three`: Kolyvagin from a Heegner system for `p ∉ {2, 3, 5}`.
  This adds `p = 11`.

### `LocalThree99.lean`: the places above 3, every odd `p`

- `irreducible_natCast_adicCompletion_of_not_dvd_discr`: if `ℓ ∤ disc K`, then `ℓ` is a uniformizer
  of `K_w` at every `w | ℓ`.
- `two_nsmul_mem_nonsingularReduction_of_isTateTerminal_IStar_zero`: if Tate's algorithm stops at
  `I₀*`, then `2 • E(F) ⊆ E₀(F)`.
  - A point with singular reduction has `x = ϖX`.
  - `P + P` has equal residues of `X` in its two summands, so it lies in `E₀`. This is TauCeti's
    `add_mem_nonsingularReduction_iff_of_isTateTerminal_IStar_zero`, which needs no Henselian
    hypothesis.
  - So `E(F)/E₀(F)` is killed by 2, whatever the residue field.
- `two_nsmul_mem_nonsingularReduction_of_isTateTerminal_IStar_zero_of_irreducible` gives the same
  over any local field in which `ℓ` is a uniformizer, for `W / ℤ` with `C • W` terminal at `I₀*`.
  - The stopping conditions transfer by `isTateTerminal_map_iff` and `Nat.Prime.pow_dvd_intCast_iff`.
  - `E₀` transfers along the variable change by `nonsingularReduction_baseChange_smul`.
  - Every unramified `M / K_w` keeps `ℓ` as a uniformizer (`IsUnramified.irreducible_algebraMap`).
- `descentClassesVanishAt_of_isTateTerminal_IStar_zero`: the local condition at `w | ℓ` for every
  odd `p`, with `m = 2`.
- `descentClassesVanishAt_E99_of_three`:
  - `C3 = (1, 0, 0, 6)` and `isTateTerminal_C3`, from round one.
  - The reduction of `E₉₉` modulo 3 is the cusp `y² = x³` at `(0, 0)`.
  - `3¹² ∤ Δ`.
- `descentClassesVanishAt_E99_of_odd`: the condition at every place of `K` for every odd prime `p`.
- `kolyvagin_E99_of_heegnerPoints_of_ne_five`: Kolyvagin from a Heegner system for `p ∉ {2, 5}`.

### `Assembly99.lean`: what strong BSD now needs

- `zsmul_heegnerPoint99_ne_nsmul`: `k • y_K ∉ pE₉₉(K)` for `k` prime to `p`.
- `kolyvagin_E99_of_heegnerPoints_zsmul`: Kolyvagin for `p ∉ {2, 5}` from a system with base point
  `k • y_K`, where `k ∣ 5`. The base case expected in §4 is `±5 y_K`.
- `strongBSD_E99_of_heegnerPoints`: `FormalConjectures.StrongBSD E₉₉.toAffine` follows from two
  inputs, both stated as hypotheses:
  - (a) for every prime `p ∉ {2, 5}`, a `RingClassHeegnerPoints` system at `p` with base point
    `k • y_K`, for a fixed `k ∣ 5`;
  - (b) `Ш(E₉₉/ℚ)[5] = 0`.

## 3. The primes

| `p` | Local condition at every place | Other Kolyvagin inputs | `Ш[p] = 0` |
|---|---|---|---|
| 2 | n/a | n/a | proved in round one (`sha_torsionBy_two_E99`) |
| 3 | proved (this round) | proved | missing the Heegner system |
| 5 | proved (odd `p`) | `ρ̄` reducible | missing T013 at `ℓ = 5`, `ψ = χ₋₃` |
| 11 | proved (this round) | proved | missing the Heegner system |
| other odd | proved (round two) | proved | missing the Heegner system |

At `p = 5`, `tasks/open/T013-twisted-odd-isogeny-descent.md` is still open (listed 17 Dec 2026). This
round did not attempt the twisted descent of target 4. Its inputs (P1) and (P2) are as recorded in
`CORNERS-BSD99-2.md` §4.

## 4. The Heegner system (target 1): where it stops

The design is the one in `CORNERS-BSD99-2.md` §2: `y′_s = c_s · Ψ(φ̂ x_{3f} − g φ̂ x_{3f})`. The
edit in §1 makes the level-11 API public. These pieces are still missing:

- **The base case, conductor 3.**
  - `yHeegner` takes `hf13 : 13 ≤ f` (`Level11HeegnerSystem.lean:3099`), through `cN11_sq_ne_one`
    (line 810) and `one_lt_natCard_pic_of_ge_thirteen` (line 879).
  - At `f = 3`, `Pic(O₃)` has order `h(−72) = 2`. The prime `11 = 2·1² + 9·1²` is represented by the
    non-principal form `[2, 0, 9]`, so its class is the nontrivial one. Since `Pic(O₃)` has order 2,
    every square in it is trivial, and the separation argument behind `cN11_sq_ne_one` has no
    analogue at `f = 3`.
  - Identifying `Ψ φ̂ (x₃ − g x₃)` with `±5 y_K` needs the coordinates of `x₃`. These are the CM
    values at the forms `[11, 4, 2]` and `[22, 4, 1]` of discriminant `−72`. No lemma computes
    them. A trace from conductor 69 would give algebraicity, but not the value.
- **`√−3 ∈ K[3]` (M3).**
  - PARI gives `polclass(−72) = x² − 377674768000x + 232381513792000000`. Its discriminant has
    squarefree part 6, so the splitting field over `K` is `K(√6) = K(√−3)`.
  - Route 1: `MainTheoremCM.splittingField_hilbertClassPolynomialInt_eq_ringClassFieldOf`
    (`Heegner/MainTheoremCM.lean:2195`) gives `K[3]` once `hilbertClassPolynomialInt 72` is
    identified with this polynomial. That identification is again a CM-value computation.
  - Route 2: Bauer's theorem, which exists as the `private` lemma
    `intermediateField_le_of_frobeniusPrimeSet_one_subset` (`MainTheoremCM.lean:1807`). It would
    need two further things:
    - a description of the primes that split completely in `K[3]`, namely
      `p = x² + 18y² ⇒ p ≡ 1 (mod 3)`;
    - an edit to that existing file to make the lemma public, which lies outside this round's
      single permitted edit.
  - Neither route was carried out.
- **`√−3 ∉ K[f]` for `3 ∤ f`.**
  - Route: `isUnramifiedAt_ringClassFieldOf` (`Kolyvagin/RingClassTower.lean`) at the primes
    above 3, against the ramification of `K(√−3)/K` there.
  - Missing: the transfer of unramifiedness to an intermediate field, and the ramification index
    of `K(√−3)/K` at `𝔭 | 3`.
  - Not attempted this round.
- **The dual isogeny `φ̂ : 11a1 → 11a3` (M4).** `BSDLadder.Velu11` gives only `π : 11a3 → 11a1`.
  - The kernel of `φ̂` is the non-rational 5-subgroup of 11a1, cut out by a quadratic factor of
    `ψ₅` over `ℚ`.
  - `φ̂ ∘ π = [5]` needs the multiplication-by-5 map on 11a3. In coordinates this is an identity of
    rational functions of degree 25.
  - Not attempted this round.
- **`frob_cong` and `conj` at conductor `3f` (M5).**
  - `frob_cong_yAtLevel` (line 4955), `trace_yAtLevel` (line 4097) and `conj_yAtLevel` (line 5295)
    are stated for `yAtLevel`, at conductor `kolyvaginConductor s`.
  - `yHeegner B σ₀ (3 · kolyvaginConductor s)` exists for `s ≠ ∅`, because `3f ≥ 39` and
    `11 ∤ 3f`. The three relations for it, and their compatibility with `φ̂` and `Ψ`, are not
    stated anywhere.

## 5. Searches behind the absence claims (17 Dec 2026)

- **octo**, query "irreducible element of discrete valuation ring iff in maximal ideal but not in
  its square". There is no direct lemma. The nearest hits are `Irreducible.maximalIdeal_eq` and
  `IsDiscreteValuationRing.irreducible_iff_uniformizer`. The argument via
  `eq_unit_mul_pow_irreducible` is in `LocalThree99`.
- **grep over Mathlib** for `ramificationIdx`: found `Ideal.ramificationIdx_eq_one`,
  `IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count` and
  `NumberField.not_dvd_discr_iff_forall_mem`, all used.
- **grep over TauCeti `Affine/Point/Index/`**: found `Bound.lean`, `Three.lean`, `Two.lean`,
  `Unramified.lean`, and `Residue/Cubic.lean` (`I₀*`).
  - `index_nonsingularReduction_le_four` bounds the index but does not exclude 3.
  - The `I₀*` coset criterion is public and is what `LocalThree99` uses.
- **`Bauer` over `TauTrack/`**: only `Heegner/MainTheoremCM.lean`, and the lemma there is `private`.
- **`ringClassFieldOf K 3`** over `TauTrack/` and TauCeti: no match.
- **`genusField`**: only TauCeti's `Multiquadratic/GenusField.lean`, which treats genus fields of
  fundamental discriminants, not ring class fields of conductor 3.
- **Theorem names containing `split` in `Kolyvagin/RingClassTower.lean` and
  `Heegner/MainTheoremCM.lean`**: `absoluteGaloisGroupMap_mem_fixingSubgroup_of_splits` and
  `splittingField_hilbertClassPolynomialInt_eq_ringClassFieldOf`. Neither describes which primes
  split completely in `K[f]`.

## 6. Builds and memory

- Every build was run one module per call under `MemoryMax=6G`, `LEAN_NUM_THREADS=2`.
- Final clean rebuilds, after deleting the build outputs of the six new modules:

  | Module | Time | Peak |
  |---|---|---|
  | `NodeLang` | 1.8 s | 0.38 GB |
  | `CuspLang` | 1.6 s | 0.38 GB |
  | `UnramifiedNode99` | 4.6 s | 1.02 GB |
  | `LocalEleven99` | 3.2 s | 1.02 GB |
  | `LocalThree99` | 3.8 s | 1.05 GB |
  | `Assembly99` | 2.2 s | 0.99 GB |

  None of these builds reported a warning.
- The highest peak of the round was 2.16 GB, for `Level11HeegnerSystem`.
- One elaboration issue came up: a statement mentioning `RingClassHeegnerPoints … Kneg2` timed out
  at `whnf`. Adding the same `attribute [local instance]` line as in `Kolyvagin99.lean`
  (`fact_neg2`, `isGalois_Kneg2`, `isTotallyComplex_Kneg2`) resolved it.

## 7. Commits on `lane/bsd99-3`

- `b73ee7c0` `Level11HeegnerSystem`: make the conductor-`f` Heegner point API public (the §1 edit).
- `0901853e` `NodeLang`, `UnramifiedNode99`.
- `b66a6793` `CuspLang`, and the generalization of `UnramifiedNode99`.
- `2b9b47c6` `LocalEleven99`.
- `e2b126b7` `LocalThree99`.
- `8e01659f` `Assembly99`.
