# BSD for Cremona's 11a2

15 December 2026, branch `deep/bsd-11a2`. Item 7 of `docs/LINKUPS-2026-12-14.md` (task T-B).

**Labels.** Cremona's labels throughout; TauCeti's labels cross them.

| Cremona | equation | TauCeti | corpus name | torsion | `c₁₁` | `Ω` |
|---|---|---|---|---|---|---|
| 11a1 = `X₀(11)` | `y² + y = x³ − x² − 10x − 20` | `curve11a2` | S52 `W1` | `ℤ/5` | 5 | `Ω₁ = 1.26920930…` |
| 11a2 | `y² + y = x³ − x² − 7820x − 263580` | `curve11a1` | `Velu11a2.W2` | 0 | 1 | `Ω₁/5` |
| 11a3 = `X₁(11)` | `y² + y = x³ − x²` | `curve11a3` | S52 `W3` | `ℤ/5` | 1 | `5Ω₁` |

New declarations about 11a2 carry `cremona11a2` in their names, because the corpus names
`BSDBridge.weakBSD_curve11a1`, `BSDBridge.strongBSD_curve11a1` refer to Cremona's 11a1 (TauCeti's
`curve11a2`).

## Results

All in `tau-track/TauTrack/Linkups/`. Every main theorem depends on `propext`, `Classical.choice`,
`Quot.sound` only.

**The isogeny** (`Velu11a2.lean`).

* `phi11a2 : Isogeny W1 W2` (`Velu11a2.lean:290`), Vélu's isogeny of the kernel
  `Φ = ⟨(5, 5)⟩ = E₁(ℚ)` followed by the identity change of variables, with
  `veluCurve_Φ11a2 : veluCurve W1 Φ11a2 = curve11a1.baseChange ℚ` (`:280`);
  `degree_phi11a2 : phi11a2.degree = 5` (`:294`).
* Vélu's rational functions, `X = NX/D²`, `Y = NY/D³`, `D = (x − 5)(x − 16)`:
  `veluX_Φ11a2`, `veluY_Φ11a2` (`:211`, `:231`); the equation of 11a2 for `(X, Y)` with a
  degree-12 cofactor, `velu11a2_cleared` (`:252`), `equation_veluX11a2_veluY11a2` (`:261`).
* `pullbackDifferential_phi11a2 : phi11a2.pullbackDifferential (invariantDifferential W2) =
  invariantDifferential W1` (`:396`), from `2Y + 1 = (2y + 1)·dX/dx` (`:369`).
* `range_pointMapHom_phi11a2_eq_bot` (`:446`): `φ` kills `E₁(ℚ)`.

**Invariants of 11a2** (`Curve11a2.lean`).

* `torsion_cremona11a2_eq_bot : AddCommGroup.torsion (curve11a1.baseChange ℚ).toAffine.Point = ⊥`
  (`:105`), by TauCeti's Nagell–Lutz: an integral torsion point has `(2y + 1)² ∣ −44`, so
  `y ∈ {0, −1}`, and `x³ − x² − 7820x − 263580` has no root mod 11 (`cubic_ne_zero`, `:50`); a
  point of order 2 gives an integral root `u = 4x` of `u³ − 4u² − 125120u − 16869104`, none mod 3
  (`cubic_two_ne_zero`, `:59`).
* `finrank_point_cremona11a2 : Module.finrank ℤ (curve11a1.baseChange ℚ).toAffine.Point = 0`
  (`:119`), along `φ` from `S52.finrank_point_curve11a2`; `card_point_cremona11a2 : Nat.card … = 1`
  (`:138`).
* `tamagawaProduct_cremona11a2 : (curve11a1.baseChange ℚ).tamagawaProduct (R := ℤ) = 1` (`:249`):
  good reduction off 11 (`:170`), and Tate's algorithm terminates at `I₁` over `ℤ₁₁` after the change
  of variables `(1, 5, 0, 5)`, which moves the node `(5, 5)` of the reduction to the origin
  (`isTateTerminal_cremona11a2_integer`, `:197`; `tamagawaNumberAt_cremona11a2_primeEleven`, `:213`).
* `isGlobalMinimal_cremona11a2` (`:259`): `Δ = −11`, `c₄ = 375376` coprime.
* `weakBSD_cremona11a2 : WeakBSD (curve11a1.baseChange ℚ).toAffine` (`:297`), from
  `BSDBridge.weakBSD_curve11a1` by `Isogeny11.weakBSD_iff_of_isogeny`.

**The real period** (`BSD11a2.lean`).

* `range_pointMapHom_phi11a2Real_eq_top` (`BSD11a2.lean:62`): `φ` is onto on real points. The
  2-division polynomial `4t³ − 4t² − 31280t − 1054319` of 11a2 has one real root `e = 102.446560…`
  and a complex pair `−50.72328… ± 1.8·10⁻⁵ i`; the bound `e ≥ 102446560248907/10¹²` makes the
  quadratic cofactor `(2x + e − 1)² + 3e² − 2e − 31281` positive, so `E₂(ℝ)` lies over `[e, ∞)` and
  TauCeti's `mem_range_pointMapHom_of_le_xCoord` applies. (Item 7 of the linkups list expected `φ`
  not to be onto on real points; it is onto, and the factor `1/5` comes from the kernel.)
* `natCard_ker_phi11a2Real` (`:98`): the real kernel has 5 points.
* `realKummerRatio_phi11a2 : phi11a2.realKummerRatio = 1 / 5` (`:130`), and
  `minimalRealPeriod_cremona11a2 : (curve11a1.baseChange ℚ).minimalRealPeriod =
  (curve11a2.baseChange ℚ).minimalRealPeriod / 5` (`:140`), by TauCeti's
  `abs_mul_minimalRealPeriod_mul_realKummerRatio_of_isGlobalMinimal`. This is the real-period form
  of `covolume_periodLattice_E11Q` (`Szpiro/FaltingsIsogeny11.lean:516`), which proves
  `covol Λ(11a1) = 5 covol Λ(11a2)` over `ℂ`.

**`Ш(11a2) = 0`** (`Selmer11a2.lean`). Let `ψ = φ̂ : E₂ → E₁`.

* `weilDualEquiv` (`Selmer11a2.lean:109`): `E₂(ℚˢ)[ψ] ≅ μ₅` as Galois modules, `Q ↦ e_φ((5,5), Q)`
  (S56's generic `weilDualAt`); `localWeilDual` (`:177`) over every extension; the restriction
  square `h1LocalWeilDual_kerRes_eq_kummerMap` (`:225`).
* `natCard_ker_dual_phi11a2_baseChange` (`:235`): `E₂(L)[ψ] = 0` when `μ₅(L) = 1`;
  `rootsOfUnity_five_placeFive` (`:302`): `μ₅(ℚ₅) = 1`, since a primitive fifth root of unity `ζ`
  gives `(2ζ + 2ζ⁴ + 1)² = 5` and `v₅(5)` is odd.
* `pullbackDifferential_dual_phi11a2 : phi11a2.dual.pullbackDifferential (invariantDifferential W1)
  = (5 : ℚ) • invariantDifferential W2` (`:332`), from `φ ∘ ψ = [5]`.
* `finiteKummerRatio_dual_phi11a2_placeFive : phi11a2.dual.finiteKummerRatio placeFive = 5`
  (`:371`), Cassels' formula `|5|₅⁻¹ · c₅(E₁)/c₅(E₂)`; hence `[E₁(ℚ₅) : ψE₂(ℚ₅)] = 5` (`:380`) and
  `natCard_localKummerCondition_dual_phi11a2_placeFive : #H¹_ψ(ℚ₅) = 5` (`:394`).
* `eq_zero_of_pow_five_eq_placeFive` (`:413`): `5^i 11^j` (`i, j < 5`) is a fifth power in `ℚ₅` only
  for `i = j = 0` (valuation for `i`; for `j`, a fifth root is `1 + 5z`, so `11^j ≡ 1 (mod 25)`).
* `eq_zero_of_mem_selmerGroup_of_kerRes_placeFive_eq_zero` (`:566`): a `ψ`-Selmer class is
  unramified outside `{5, 11}` (`:528`), its Kummer element is `5^i 11^j` up to fifth powers
  (`Szpiro.SelmerDual.exists_eq_mul_pow_of_mem_selmerGroup`), and it is zero once it vanishes at 5.
  So restriction to `ℚ₅` embeds `Sel_ψ` in `H¹_ψ(ℚ₅)`:
  `natCard_selmerGroup_dual_phi11a2_le : Nat.card (phi11a2.dual.selmerGroup τ) ≤ 5` (`:614`).
* `natCard_selmerGroup_dual_phi11a2 : Nat.card (phi11a2.dual.selmerGroup τ) =
  (Hom.ofIsogeny phi11a2.dual).pointMapHom.range.index` (`:632`), both sides `5`
  (`index_range_dual_phi11a2`, `:621`, uses `E₂(ℚ) = 0`).
* **`sha_cremona11a2_eq_bot : (curve11a1.baseChange ℚ).sha = ⊥`** (`:654`), from `Ш(11a1) = 0`
  (`Index11.sha_curve11a2_eq_bot`) by `Isogeny11.sha_eq_bot_of_card_selmerGroup_eq_index`;
  `tateShafarevich_cremona11a2_eq_bot` (`:668`) for the group of `formal-conjectures`.

**BSD** (`BSD11a2.lean`).

* `bsdQuotient_cremona11a2 : (curve11a1.baseChange ℚ).bsdQuotient =
  (curve11a2.baseChange ℚ).bsdQuotient` (`:159`): `(Ω₁/5)·1·1·1/1² = Ω₁/5`.
* **`birchSwinnertonDyer_cremona11a2 : (curve11a1.baseChange ℚ).BirchSwinnertonDyer`** (`:176`), by
  TauCeti's `birchSwinnertonDyer_iff_of_bsdQuotient_eq` from `Index11.birchSwinnertonDyer_curve11a2`.
* `exists_isContinuationOn_univ_cremona11a2` (`:182`): `L(11a2, s) = L(11a1, s)` is entire.
* **`strongBSD_cremona11a2 : StrongBSD (curve11a1.baseChange ℚ).toAffine`** (`:191`).
* **`strongBSD_isogenyClass_X₀_11`** (`:200`):

  ```lean
  theorem strongBSD_isogenyClass_X₀_11 :
      StrongBSD (curve11a2.baseChange ℚ).toAffine ∧ StrongBSD (curve11a1.baseChange ℚ).toAffine ∧
        StrongBSD (curve11a3.baseChange ℚ).toAffine
  ```

  and `birchSwinnertonDyer_isogenyClass_X₀_11` (`:208`) in TauCeti's form.

## Classical results reached

* Vélu's formulas (J. Vélu, C. R. Acad. Sci. Paris 273, 1971) for the quotient `X₀(11)/C` by the
  cuspidal subgroup `C = E₁(ℚ)` (Ogg 1974, Mazur 1977): the curve 11a2.
* Cassels' local formula for the Kummer ratio of an isogeny (Cassels, *Arithmetic on curves of
  genus 1, VIII*, 1965), at `ℝ` for `φ` and at `5` for `ψ`.
* The isogeny invariance of the BSD quotient (Cassels 1965; Tate, Séminaire Bourbaki 306, 1966),
  here for this pair from the explicit local data, with `#Ш(E₂) = 1` from the `ψ`-descent.
* Nagell–Lutz (1935–37) and Tate's algorithm (1975) through TauCeti.

## Numerics

`scripts/numerics/bsd_11a2.py` (exact, asserting; run with
`systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 ~/Math/.venv/bin/python`): the
Vélu formulas against the Vélu sums, the cofactor of `velu11a2_cleared`, `φ^*ω₂ = ω₁`, the
Nagell–Lutz exclusions, Tate at 11 after `(1, 5, 0, 5)`, the real root bound, the 5-adic identities;
`Ω(11a1) = 5 Ω(11a2)` to 20 digits as calibration.

## Builds

Each module was built from `tau-track/` with
`systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 env LEAN_NUM_THREADS=2
LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152 lake build TauTrack.Linkups.<Module>`; all succeed,
the largest resident set reported by `/usr/bin/time` was 5.7 GB (the `Selmer11a2` build; the module
itself compiles in about 8 s).

## Search record

`git grep -ln "curve11a1\b" -- tau-track/TauTrack` on 15 December 2026, before this branch's files:
`BSDBridge/All.lean`, `BSDBridge/Main.lean`, `Linkups/Isogeny11.lean` (only names such as
`weakBSD_curve11a1`, which concern Cremona's 11a1), and `Szpiro/FaltingsIsogeny11.lean` (period
lattice, Faltings height, `isCoprime_curve11a1`). In TauCeti, `grep -rln curve11a1` lists
`MinimalModel/WorkedExamples/CanonicalEquations.lean`, `MinimalModel/WorkedExamples/Reduced.lean`,
`TateAlgorithm/WorkedExamples.lean`.

## Open points

* `Sel_ψ(11a2) ≅ E₁(ℚ)` is proved as an equality of orders (with the Kummer map injective);
  `Sel_φ(11a1)` was not needed and is not computed.
* `natCard_ker_dual_phi11a2_baseChange` and the Weil-dual square are written for `ψ`; the argument
  is general (any isogeny whose kernel is generated by a rational point), and could move to the
  generic section of `S56/Sha27ThreeMuEquiv.lean` next to `weilDualAt`.
* `rootsOfUnity_five_placeFive` and `eq_zero_of_pow_five_eq_placeFive` are specific to `ℚ₅`; the
  same two arguments give `μ_p(ℚ_p) = 1` for odd `p` and the `p`-th power test in `ℚ_p` in general.
