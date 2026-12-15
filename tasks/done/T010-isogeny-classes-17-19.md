# T010: The isogeny classes of `X₀(17)` and `X₀(19)`, and BSD along isogenies of prime degree

Base branch: `deep/2026-12-14-part2` at `afe1166` or later (or `main`, once pull request 21 is merged).
Folder for new files: `tau-track/TauTrack/IsogenyBSD/`. Existing files that may change: none. Size estimate:
3 000–6 000 lines. Written: 15 Dec 2026.

## Goal

Strong BSD now holds for the three curves `X₀(11)`, `X₀(17)`, `X₀(19)` (STRUCTURES 1.288), and for the other two
curves isogenous to `X₀(11)` (1.280, 1.284). This task carries it to every curve isogenous to `X₀(17)` and `X₀(19)`:
five new curves, 17a2, 17a3, 17a4, 19a2 and 19a3. The aim behind the instances is general. Every step that moves
BSD across an isogeny should be proved once, for an isogeny of prime degree over `ℚ` with finite local data, and then
applied edge by edge. Three general theorems are wanted:
- a transfer theorem for BSD along an isogeny in rank 0;
- a 2-isogeny descent;
- an odd-degree descent for kernels `ℤ/p` and `μ_p`.

When this task is done, the ten curves of conductor 11, 17 and 19 in Cremona's tables are covered by general
theorems and edge data, and the next isogeny class costs only its data.

## The data

All models are minimal and reduced (Cremona's labels; LMFDB orders the classes differently). The values below were
computed with PARI as calibration. Step 0 recomputes them.

**Class 17a** (all `Δ = ±17^k`, split multiplicative reduction at 17, `L(E, 1) = 0.38676993838778004330…`,
analytic `Ш` = 1 for every curve):

| curve | `[a₁, a₂, a₃, a₄, a₆]` | `Δ` | `E(ℚ)` | `c₁₇` | `Ω / Ω(17a1)` | `L(E, 1)/Ω` |
|---|---|---|---|---|---|---|
| 17a1 (`E17Q`) | `[1, −1, 1, −1, −14]` | `−17⁴` | `ℤ/4`, `⟨(7, 13)⟩` | 4 | 1 | 1/4 |
| 17a2 | `[1, −1, 1, −6, −4]` | `17²` | `ℤ/2 × ℤ/2`: `(−1, 0)`, `(−5/4, 1/8)`, `(3, −2)` | 2 | 2 | 1/8 |
| 17a3 | `[1, −1, 1, −91, −310]` | `17` | `ℤ/2`, `⟨(−21/4, 17/8)⟩` | 1 | 1 | 1/4 |
| 17a4 | `[1, −1, 1, −1, 0]` | `17` | `ℤ/4`, `⟨(0, 0)⟩` | 1 | 4 | 1/16 |

`Ω(17a1) = 1.54707975355112017320…`. The 2-isogenies form a star centred at 17a2:
- 17a2 → 17a1 with kernel `{O, (−1, 0)}`;
- 17a2 → 17a3 with kernel `{O, (3, −2)}`;
- 17a2 → 17a4 with kernel `{O, (−5/4, 1/8)}`.

The duals have kernels:
- `{O, (11/4, −15/8)}` on 17a1, the double of `(7, 13)`;
- `{O, (−21/4, 17/8)}` on 17a3;
- `{O, (1, −1)}` on 17a4.

**Class 19a** (`L(E, 1) = 0.45325324449610360357…`, analytic `Ш` = 1 for every curve):

| curve | `[a₁, a₂, a₃, a₄, a₆]` | `Δ` | `E(ℚ)` | `c₁₉` | `Ω / Ω(19a1)` | `L(E, 1)/Ω` |
|---|---|---|---|---|---|---|
| 19a1 (`E19Q`) | `[0, 1, 1, −9, −15]` | `−19³` | `ℤ/3`, `⟨(5, 9)⟩` | 3 | 1 | 1/3 |
| 19a2 | `[0, 1, 1, −769, −8470]` | `−19` | `0` | 1 | 1/3 | 1 |
| 19a3 | `[0, 1, 1, 1, 0]` | `−19` | `ℤ/3`, `⟨(0, 0)⟩` | 1 | 3 | 1/9 |

`Ω(19a1) = 1.35975973348831081073…`. The 3-isogenies form a chain:
- 19a3 → 19a1 with kernel `{O, (0, 0), (0, −1)}`, which is `isogeny19` / `phi19` of `GenusOneBSD/Velu19.lean`;
- 19a1 → 19a2 with kernel `{O, (5, 9), (5, −10)}`.

The dual isogenies 19a1 → 19a3 and 19a2 → 19a1 have kernels isomorphic to `μ₃`, at `x = −4/3` and `x = −49/3`
respectively, with points over `ℚ(√−3)`.

**Expected Selmer orders.** For each new curve `E′`, one isogeny `ψ : E′ → E` to a curve already done, with
`Ш(E′)[ψ] = 0`, so `#Sel_ψ(E′) = [E(ℚ) : ψE′(ℚ)]`. Do the new curves in an order such that the target `E` is
already done:

| `E′` | `ψ` | `ker ψ` | `[E(ℚ) : ψE′(ℚ)]` |
|---|---|---|---|
| 19a3 | `isogeny19 : 19a3 → 19a1` | `ℤ/3` | 3 |
| 19a2 | `19a2 → 19a1` | `μ₃` | 3 |
| 17a2 | `17a2 → 17a1` | `{O, (−1, 0)}` | 2 |
| 17a3 | `17a3 → 17a2` | `{O, (−21/4, 17/8)}` | 4 |
| 17a4 | `17a4 → 17a2` | `{O, (1, −1)}` | 2 |

## Target statements

1. **Transfer in rank 0 (general).** For an isogeny `φ : E₁ → E₂` over `ℚ` between globally minimal models, take
   the following as given:
   - rank 0;
   - `Ш(E₁) = Ш(E₂) = 0`;
   - the finite identity `|c|·r_ℝ(φ)·c(E₂)·#E₁(ℚ)_tors² = c(E₁)·#E₂(ℚ)_tors²`, where `φ^*ω₂ = c·ω₁` and
     `r_ℝ(φ)` is TauCeti's `realKummerRatio`.

   Then `BirchSwinnertonDyer E₁ ↔ BirchSwinnertonDyer E₂`, and the same for `StrongBSD` when `L(E₂, s)` is entire.
   The `iff` lets one theorem serve an edge in either direction. Suggested name:
   `birchSwinnertonDyer_iff_of_isogeny_of_rank_zero`. Check on 19a3 → 19a1: `|c| = 1`, `r_ℝ = 1/3`, and
   `1·(1/3)·3·3² = 1·3²`. The tools are already proved:
   - `realKummerRatio_eq_of_isGlobalMinimal`, which gives `Ω(E₂) = |c|·r_ℝ(φ)·Ω(E₁)`;
   - TauCeti's `birchSwinnertonDyer_iff_of_bsdQuotient_eq`;
   - the corpus's `strongBSD_iff_of_isogeny` and `sha_eq_bot_of_card_selmerGroup_eq_index` (1.280).

   A version that reads `#E₂(ℚ)_tors` and `c(E₂)` off `E₁` and the kernel is welcome; the plain form comes first.
2. **2-isogeny descent over `ℚ` (general).** For `E : y² = x(x² + ax + b)` with `a, b ∈ ℤ`, `b(a² − 4b) ≠ 0`, and the
   2-isogeny `φ` with kernel `{O, (0, 0)}`:
   - identify `Sel_φ(E/ℚ)` with the classes `d ∈ ℚ^×/ℚ^{×2}` such that `d ∣ b` and `N² = dM⁴ + aM²e² + (b/d)e⁴` has
     a non-trivial solution in every completion `ℚ_v`;
   - or prove at least the upper bound: `Sel_φ` injects into the `d ∣ b` satisfying the local conditions at a given
     finite set of places.

   Include a way to move a curve with a rational 2-torsion point to this form by a change of variables
   (`Selmer17a1.lean` does this for 17a1). A search on 15 Dec 2026 found no 2-isogeny descent in the corpus or in
   Tau Ceti: `grep -rlE 'TwoIsogeny|twoIsogeny|two_isogeny|2-isogeny'` over `tau-track/TauTrack` and
   `tau-track/.lake/packages/TauCeti/TauCeti` returned nothing.
3. **Odd prime-degree descent over `ℚ` (general).** A Vélu isogeny `φ : E′ → E` of odd prime degree `p` with kernel
   `ℤ/p` or `μ_p`, at a prime level `N`. The `T009` report records the shape:
   - `c_N(E) = p`, `c_N(E′) = 1`, `c_p = 1`;
   - `p` not a `p`-th power modulo `N`;
   - for kernel `μ_p`, `μ_p(ℚ_p) = 1`, as in 1.284.

   It should bound `#Sel_φ` by local data. The tools are TauCeti's
   `relIndex_selmerGroup_relaxedAt_mul_relIndex_strictAt_dual_le` (the orthogonality bound) and the corpus's
   `ShaThree19*.lean` and `Linkups/Selmer11a2.lean`.
4. **The five curves.** For each of 17a2, 17a3, 17a4, 19a2 and 19a3:
   - the torsion, Tamagawa product and global minimality;
   - rank 0, along the isogeny;
   - `Ш = 0` from the Selmer order in the table above;
   - `BirchSwinnertonDyer` and `StrongBSD`.

   Prove the Vélu isogenies not yet in Lean, with `φ^*ω` computed. 19a3 should be quick:
   `ShaThree19.natCard_selmerGroup_isogeny19_le` already gives `#Sel ≤ 3`.
5. **The classes.**
   - `strongBSD_isogenyClass_X₀_17`: four curves.
   - `strongBSD_isogenyClass_X₀_19`: three curves.
   - `strongBSD_conductor_11_17_19`: the ten curves of conductor 11, 17 and 19 in Cremona's tables, as one
     conjunction, with `strongBSD_isogenyClass_X₀_11` from `Linkups/BSD11a2.lean`. It is a conjunction of ten
     instances; it does not state that the list of curves of these conductors is complete.

## Stages

0. A script `scripts/numerics/isogeny_classes_17_19.py`, with exact assertions where possible:
   - the models, discriminants, torsion and Tamagawa numbers;
   - the kernels;
   - `φ^*ω = c·ω` for each edge, between the minimal models;
   - the real Kummer ratios;
   - the identity of target 1 on each edge.

   `mpmath` periods are printed as evidence only.
1. Target 1, and 19a3 through it: `Ш(19a3) = 0` from `natCard_selmerGroup_isogeny19_le`, then BSD and strong BSD.
2. Target 2, then 17a2, 17a3 and 17a4, in that order.
3. Target 3, then 19a2.
4. Target 5.

Stretch:
- recover 11a2 and 11a3 (1.280, 1.284) as instances of targets 1 and 3;
- state target 1 with `Ш(E₂) = 0` replaced by the Selmer equality of 1.280's criterion, so that one theorem takes
  edge data to BSD.

## What exists

- STRUCTURES 1.280: `Linkups/Isogeny11.lean`.
  - `weakBSD_iff_of_isogeny`, `strongBSD_iff_of_isogeny`;
  - `sha_eq_bot_of_card_selmerGroup_eq_index`: `Ш(E₁) = 0` from `Ш(E₂) = 0` and `#Sel_φ(E₁) =
    [E₂(K) : φE₁(K)]`, for `φ : E₁ → E₂`.
- STRUCTURES 1.284: `Linkups/{Velu11a2, Curve11a2, Selmer11a2, BSD11a2}.lean`, the template for one edge. It has:
  - Vélu's isogeny with `φ^*ω` computed;
  - the real Kummer ratio from the real kernel and image;
  - the `μ₅` descent with the local condition at 5 alone.
- STRUCTURES 1.286–1.288: `GenusOneBSD/` and `BSDBridge/StrongBSDCurves.lean`.
  - `Velu19.lean` (`phi19`), `ShaThree19*.lean` (`isogeny19`, the 3-descent), `Selmer17a1.lean` (a 2-descent);
  - `PrimeLevelInvariants.lean`: Tamagawa products for split `I_k`;
  - `strongBSD_curve17a1`, `strongBSD_curve19a1`, `sha_E17Q_eq_bot`, `sha_E19Q_eq_bot`.
- Tau Ceti, `AlgebraicGeometry/EllipticCurve/BirchSwinnertonDyer/Isogeny.lean`:
  - the master identity `bsdQuotient_mul_card_sha_mul_kummerRatioProduct_mul_kummerRatio_dual`;
  - `bsdQuotient_mul_card_selmerGroup_dual`, `bsdQuotient_eq_of_card_selmerGroup_and_card_range_shaMap`,
    `birchSwinnertonDyer_iff_of_bsdQuotient_eq`.
- Tau Ceti, `…/Affine/Point/Index/Isogeny/ProductFormula.lean`:
  - Cassels' product formula `minimalRealPeriod_mul_tamagawaProduct_mul_kummerRatioProduct`;
  - `finprod_finiteKummerRatio_eq_of_isGlobalMinimal`, `realKummerRatio_eq_of_isGlobalMinimal`.
- Tau Ceti, `…/GaloisCohomology/Selmer/Isogeny/Comparison.lean`: the orthogonality bound, which is the half of
  Poitou–Tate that reciprocity gives. `…/Isogeny/Velu/`: Vélu's construction.

## Route

A suggestion; a better route is welcome.
- The Ω side needs no new analysis. With `Ш` trivial on both sides and rank 0, the two BSD quotients are
  `Ω·c/#tors²`, and `Ω(E₂) = |c|·r_ℝ(φ)·Ω(E₁)` is already a theorem. Each edge then reduces to integers and one
  real Kummer ratio.
- For odd degree, `r_ℝ(φ) = 1/#ker φ(ℝ)`, since `φ` is onto on real points.
- For the 2-isogenies, the real image needs the component count: 17a2, 17a3 and 17a4 have `Δ > 0`, so two real
  components.
- For the 2-isogeny descent, the local conditions are Hilbert-symbol conditions. At odd `v ∤ b(a² − 4b)`, every unit
  `d` is in the local image. So only `v ∈ {∞, 2, 17}` matter for class 17a.

## Acceptance

- `lake build TauTrack.IsogenyBSD.<Module>` for each new module, under the cap, exit 0.
- `#print axioms` = `[propext, Classical.choice, Quot.sound]` for the targets 1–3 as proved, and for:
  - `strongBSD_curve17a2`, `strongBSD_curve17a3`, `strongBSD_curve17a4`, `strongBSD_curve19a2`,
    `strongBSD_curve19a3`;
  - `strongBSD_isogenyClass_X₀_17`, `strongBSD_isogenyClass_X₀_19`, `strongBSD_conductor_11_17_19`.
- `scripts/numerics/isogeny_classes_17_19.py` exits 0.
- The report gives, for each general theorem, its exact hypotheses, and says which are finite data checked by
  `decide` and which are proofs.

## Report

Written 15 Dec 2026. Branch `task/T010-isogeny-classes-17-19`, based on `deep/2026-12-14-part2` at `aa84c3a`.
No existing Lean files were modified; all new Lean code lives under `tau-track/TauTrack/IsogenyBSD/`.

### 1. Modules added

| File | Lines | Scope |
|---|---|---|
| `scripts/numerics/isogeny_classes_17_19.py` | 413 | Stage 0 exact arithmetic script (models, discriminants, torsion, Tamagawa numbers, Vélu maps, differential pullbacks, real Kummer ratios, Target 1 transfer identities, Target 2 local Selmer survivors; `mpmath` periods printed as evidence only). |
| `tau-track/TauTrack/IsogenyBSD/Transfer.lean` | 645 | Target 1: general rank-0 BSD transfer (`birchSwinnertonDyer_iff_of_isogeny_of_rank_zero`, `strongBSD_iff_of_isogeny_of_rank_zero`, and one-shot Selmer-to-StrongBSD variants `strongBSD_of_isogeny_of_selmer_le`, `strongBSD_target_of_isogeny_of_dual_selmer_le`), plus Tamagawa-product and odd-degree real Kummer ratio helpers. |
| `tau-track/TauTrack/IsogenyBSD/Curve19a3.lean` | 196 | Stage 1: `19a3` minimality, `c₁₉ = 1`, `∏ c_v = 1`, torsion `3`, `realKummerRatio = 1/3`, `Ш = ⊥`, `BirchSwinnertonDyer`, and `strongBSD_curve19a3`. |
| `tau-track/TauTrack/IsogenyBSD/TwoIsogenyDescent.lean` | 2 622 | Target 2: general 2-isogeny descent over `ℚ` for `y² = x(x² + ax + b)` (`twoIsogeny`, full local-quartic Selmer characterization `mem_selmerGroup_twoIsogeny_iff`, divisor restriction `dvd_b_of_mem_selmerGroup_twoIsogeny`, cardinality bound `card_selmerGroup_twoIsogeny_le`, variable-change Selmer transport `card_selmerGroup_congr_of_variableChange` / `card_selmerGroup_dual_congr_of_variableChange`, real Kummer ratio lemmas, and reusable real and 2-adic local obstruction lemmas). |
| `tau-track/TauTrack/IsogenyBSD/Class17a.lean` | 1 301 | Stage 2B: `conjugatedTwoIsogeny` and real-image helpers; curves `17a2`, `17a3`, `17a4` (minimality, Tamagawa products `2, 1, 1`, torsion `4, 2, 4`, Selmer bounds `≤ 2, ≤ 4, ≤ 2`, rank 0, `Ш = ⊥`, `BirchSwinnertonDyer`, `strongBSD_curve17a2`, `strongBSD_curve17a3`, `strongBSD_curve17a4`) and `strongBSD_isogenyClass_X₀_17`. |
| `tau-track/TauTrack/IsogenyBSD/OddPrimeIsogenyDescent.lean` | 2 160 | Target 3: general odd prime-degree isogeny descent over `ℚ` covering both `μ_p`-kernel (`card_selmerGroup_dual_le_of_odd_prime_isogeny`) and `ℤ/p`-kernel (`selmerGroup_dual_eq_bot_and_card_selmerGroup_le_of_odd_prime_isogeny`), with general `μ_p(ℚ_p) = 1`, `p^i N^j ∈ (ℚ_Nˣ)^p → p ∣ i ∧ p ∣ j`, two linearly independent cyclotomic characters unramified outside `{p, N}`, and archimedean subsingleton `H¹(G_ℝ, E₁[φ])`. |
| `tau-track/TauTrack/IsogenyBSD/Class19a.lean` | 566 | Stage 3B: `19a2` (`[0, 1, 1, −769, −8470]`, `Δ = −19`, `c₁₉ = 1`, `#tors = 1` via Nagell–Lutz), Vélu 3-isogeny `isogeny19a2 : 19a1 → 19a2` with `φ^*ω₂ = ω₁`, `#Sel_{φ̂}(19a2) ≤ 3` via Target 3 Direction B, `Ш = ⊥`, `strongBSD_curve19a2`, and `strongBSD_isogenyClass_X₀_19`. |
| `tau-track/TauTrack/IsogenyBSD/Conductor11_17_19.lean` | 168 | Stage 4 + Stretch: recovery of `11a2` and `11a3` directly from Targets 1 and 3 (`card_selmerGroup_dual_phi11a2_le_via_general`, `strongBSD_cremona11a2_via_general`, `selmerGroup_dual_phi11_eq_bot_and_card_selmerGroup_le_via_general`, `strongBSD_curve11a3_via_general`), and the ten-curve conjunction `strongBSD_conductor_11_17_19`. |

Total: 7 658 lines of Lean across 7 modules plus 413 lines of Python.

### 2. General theorems: exact hypotheses (finite `decide` data vs. proofs)

#### Target 1 — Rank-0 BSD transfer (`Transfer.lean`)

1. **`birchSwinnertonDyer_iff_of_isogeny_of_rank_zero`** and **`strongBSD_iff_of_isogeny_of_rank_zero`**:
   - *Inputs (all proofs)*:
     - `φ : Isogeny E₁.toAffine E₂.toAffine` between elliptic curves over `ℚ`;
     - `hmin₁ : IsGlobalMinimal ℤ E₁`, `hmin₂ : IsGlobalMinimal ℤ E₂` (each discharged for minimal models by `isGlobalMinimal_of_coprime_c4_Δ`, whose only finite check is `gcd(c₄, Δ) = 1` via `decide`/`norm_num`);
     - `hrank₁ : Module.finrank ℤ E₁.toAffine.Point = 0`;
     - `hsha₁ : E₁.sha = ⊥`, `hsha₂ : E₂.sha = ⊥`;
     - `hc : φ.pullbackDifferential (invariantDifferential E₂.toAffine) = c • invariantDifferential E₁.toAffine` (for `c : ℚ`);
     - `htransfer : |(c : ℝ)| * (φ.realKummerRatio : ℝ) * (E₂.tamagawaProduct (R := ℤ) : ℝ) * (Nat.card (AddCommGroup.torsion E₁.toAffine.Point) : ℝ) ^ 2 = (E₁.tamagawaProduct (R := ℤ) : ℝ) * (Nat.card (AddCommGroup.torsion E₂.toAffine.Point) : ℝ) ^ 2` (discharged by `norm_num` once the invariants are rewritten);
     - for `strongBSD_iff_of_isogeny_of_rank_zero`: `hcont : ∃ F, LSeries.IsContinuationOn ((↑) ∘ E₂.LFunction) F Set.univ`.
   - *Conclusion*: `E₁.BirchSwinnertonDyer ↔ E₂.BirchSwinnertonDyer` (respectively `StrongBSD E₁.toAffine ↔ StrongBSD E₂.toAffine`).

2. **One-shot Selmer-to-StrongBSD variants (stretch)** — **`strongBSD_of_isogeny_of_selmer_le`** (transfer from target `E₂` to source `E₁`) and **`strongBSD_target_of_isogeny_of_dual_selmer_le`** (transfer from source `E₁` to target `E₂`), together with equality variants `*_eq`:
   - *Inputs*: replace `hsha₁` (respectively `hsha₂`) by a choice of embeddings `τ` and a sharp Selmer bound `Nat.card (φ.selmerGroup τ) ≤ (Hom.ofIsogeny φ).pointMapHom.range.index` (respectively `Nat.card (φ.dual.selmerGroup τ) ≤ (Hom.ofIsogeny φ.dual).pointMapHom.range.index`), plus `BirchSwinnertonDyer` and entire continuation on the known side.
   - *Conclusion*: `finrank = 0 ∧ sha = ⊥ ∧ BirchSwinnertonDyer ∧ FormalConjectures.StrongBSD` on the new curve.
   - *Remark*: Every one of the seven non-optimal curves (`11a2`, `11a3`, `17a2`, `17a3`, `17a4`, `19a2`, `19a3`) is proved through these two one-shot theorems.

#### Target 2 — General 2-isogeny descent over `ℚ` (`TwoIsogenyDescent.lean`)

1. **`mem_selmerGroup_twoIsogeny_iff`**:
   - *Inputs*: `a b : ℤ`, `hb : b ≠ 0`, `hd : a ^ 2 - 4 * b ≠ 0` (finite integer checks by `norm_num`/`decide`), `τ`, a class `c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny (twoIsogeny a b hb hd).dual).KerCoeff`, and `d : ℚˣ` with `twoIsogenyKummerEquivQ a b hb hd c = Additive.ofMul (QuotientGroup.mk d)`.
   - *Conclusion*: `c ∈ (twoIsogeny a b hb hd).dual.selmerGroup τ` if and only if for every place `v` of `ℚ`, the quartic `N² = d M⁴ + a M² e² + (b / d) e⁴` has a nontrivial solution `(M, e, N)` in `v.Completion` (`M ≠ 0 ∨ e ≠ 0`).
   - *Note*: `dvd_b_of_mem_selmerGroup_twoIsogeny` unconditionally proves that the canonical squarefree integer representative `d = squarefreeRep [c]` satisfies `Squarefree d`, `d ≠ 0`, `d ∣ b`, and local solubility at every place `v`.

2. **`card_selmerGroup_twoIsogeny_le`**:
   - *Inputs*: `a b : ℤ`, `hb : b ≠ 0`, `hd : a ^ 2 - 4 * b ≠ 0`, `τ`, a finite candidate set `S : Finset ℤ`, and one proof `hS` showing that every nonzero squarefree `d ∣ b` whose quartic is locally soluble at every place of `ℚ` belongs to `S`.
   - *Conclusion*: `Nat.card ((twoIsogeny a b hb hd).dual.selmerGroup τ) ≤ S.card`.
   - *Variable-change transport*: `card_selmerGroup_congr_of_variableChange`, `card_selmerGroup_dual_congr_of_variableChange`, and `Class17a.card_selmerGroup_dual_conjugatedTwoIsogeny` transport this bound to any curve with a rational 2-torsion point given explicit rational variable changes `C₁ • E₁ = E_{a,b}` and `C₂ • E_{-2a, a²-4b} = E₂` (checked by `norm_num`/algebra).
   - *Reusable local obstruction lemmas*: `not_exists_quartic_real_of_neg_of_disc_neg` (`d < 0`, `a² - 4b < 0`), `not_exists_quartic_real_of_neg_of_a_le_zero` (`d < 0`, `a ≤ 0`, `b > 0`), and `not_exists_quartic_padic2_of_v2_one_and_a_mod_four` (`v₂(d) = 1`, `b` odd, `a ≡ 2 (mod 4)`). In `Class17a.lean`, `17a2 → 17a1` (`(a, b) = (30, 289)`), `17a3 → 17a2` (`(132, 4352)`), and `17a4 → 17a2` (`(-18, 17)`) use only these lemmas plus prime-divisibility case splits (with finite `norm_num`/`decide` checks on `a, b` and `¬ IsUnit 2`, `¬ IsUnit 17`).

#### Target 3 — General odd prime-degree isogeny descent over `ℚ` (`OddPrimeIsogenyDescent.lean`)

1. **Direction B (`ker φ̂ ≅ μ_p`) — `card_selmerGroup_dual_le_of_odd_prime_isogeny`**:
   - *Finite arithmetic data (checked by `norm_num` / `decide`)*:
     - `p N k₁ k₂ : ℕ`;
     - `hp : p.Prime`, `hp2 : p ≠ 2`, `hN : N.Prime`, `hpN : p ≠ N`, `hp_div : p ∣ N - 1`, `hk₁ : k₁ < 12`, `hk₂ : k₂ < 12` (`norm_num`);
     - `hnotpow : (p : ZMod N) ^ ((N - 1) / p) ≠ 1` (`by decide`, a single modular-power check: `3⁶ ≡ 7 ≠ 1 (mod 19)` for `19a2`, `5² ≡ 3 ≠ 1 (mod 11)` for `11a2`);
     - `hΔ₁ : |W₁.Δ| = (N : ℤ) ^ k₁`, `hΔ₂ : |W₂.Δ| = (N : ℤ) ^ k₂` (`decide`/`norm_num`).
   - *Proof inputs*:
     - `φ : Isogeny (W₁.baseChange ℚ).toAffine (W₂.baseChange ℚ).toAffine`, `hdeg : φ.degree = p`, `hdiff : φ^*ω₂ = 1 • ω₁`;
     - rational nonzero kernel generator `P₀ : (W₁.baseChange ℚ).toAffine.Point` with `hP₀_ne : P₀ ≠ 0` and `hP₀_ker : (Hom.ofIsogeny φ).pointMap P₀ = 0`;
     - Tamagawa numbers at `N`: `htam₁ : c_N(E₁) = p`, `htam₂ : c_N(E₂) = 1`;
     - `hsel_bot : φ.selmerGroup τ = ⊥` (discharged in 1 line by `selmerGroup_eq_bot_of_sha_eq_bot_of_card_point_eq_one` whenever `Ш(E₁) = ⊥` and `#E₂(ℚ) = 1`).
   - *Conclusion*: `Nat.card (φ.dual.selmerGroup τ) ≤ p`.
   - *Remark*: Does **not** require `N` to be a non-`p`-th-power in `ℚ_p` (which fails for `19 ≡ 7³ (mod 27)` at `p = 3`); instead uses the orthogonality bound at `S = {p, N}` with two linearly independent cyclotomic characters (`exists_two_cyclotomic_chars`), general `μ_p(ℚ_p) = 1` (`rootsOfUnity_prime_place_eq_one`), and archimedean `H¹(G_ℝ, E₁[φ]) = 0` (`subsingleton_H1_kerCoeff_infinitePlace`).

2. **Direction A (`ker φ ≅ ℤ/p`) — `selmerGroup_dual_eq_bot_and_card_selmerGroup_le_of_odd_prime_isogeny`**:
   - *Inputs*: Identical finite data and proof inputs to Direction B, with the Tamagawa numbers swapped (`htam₁ : c_N(E₁) = 1`, `htam₂ : c_N(E₂) = p`) and **no** `hsel_bot` hypothesis needed (`φ.dual.selmerGroup τ = ⊥` is proved as part of the conclusion).
   - *Conclusion*: `φ.dual.selmerGroup τ = ⊥ ∧ Nat.card (φ.selmerGroup τ) ≤ p`.
   - *Instantiations*: Direction B proves `#Sel_{φ̂}(19a2) ≤ 3` (`Class19a.lean`) and recovers `#Sel_{φ̂}(11a2) ≤ 5` (`Conductor11_17_19.lean`); Direction A recovers `Sel_{φ̂}(11a1) = ⊥ ∧ #Sel_φ(11a3) ≤ 5` (`Conductor11_17_19.lean`).

### 3. Verification

- **Builds (all under `MemoryMax=8G`, `MemorySwapMax=0`, `LEAN_NUM_THREADS=2`, `LEAN_MAIN_USE_THREAD=1`, `LEAN_STACK_SIZE_KB=2097152`)**:
  - `lake build TauTrack.IsogenyBSD.Transfer` — exit 0, 0 warnings.
  - `lake build TauTrack.IsogenyBSD.Curve19a3` — exit 0, 0 warnings.
  - `lake build TauTrack.IsogenyBSD.TwoIsogenyDescent` — exit 0, 0 warnings.
  - `lake build TauTrack.IsogenyBSD.Class17a` — exit 0, 0 warnings.
  - `lake build TauTrack.IsogenyBSD.OddPrimeIsogenyDescent` — exit 0, 0 warnings.
  - `lake build TauTrack.IsogenyBSD.Class19a` — exit 0, 0 warnings.
  - `lake build TauTrack.IsogenyBSD.Conductor11_17_19` — exit 0, 0 warnings.
- **Forbidden tokens**: `grep -rnE '\b(sorry|admit|axiom|native_decide)\b' tau-track/TauTrack/IsogenyBSD/` — 0 matches. Zero uses of `decide +kernel`.
- **Axiom check** (`lake env lean` under the 8 GiB cap; elapsed 3.05 s, peak RSS 5.52 GiB): all 31 checked declarations depend strictly on `[propext, Classical.choice, Quot.sound]`:
  - Target 1: `birchSwinnertonDyer_iff_of_isogeny_of_rank_zero`, `strongBSD_iff_of_isogeny_of_rank_zero`, `strongBSD_of_isogeny_of_selmer_le`, `strongBSD_target_of_isogeny_of_dual_selmer_le`;
  - Target 2: `mem_selmerGroup_twoIsogeny_iff`, `dvd_b_of_mem_selmerGroup_twoIsogeny`, `card_selmerGroup_twoIsogeny_le`, `card_selmerGroup_congr_of_variableChange`, `card_selmerGroup_dual_congr_of_variableChange`, `not_exists_quartic_real_of_neg_of_disc_neg`, `not_exists_quartic_real_of_neg_of_a_le_zero`, `not_exists_quartic_padic2_of_v2_one_and_a_mod_four`;
  - Target 3: `rootsOfUnity_prime_place_eq_one`, `prime_dvd_of_pow_prime_eq`, `exists_two_cyclotomic_chars`, `sq_le_natCard_relaxedSelmer_of_rational_ker`, `card_selmerGroup_dual_le_of_odd_prime_isogeny`, `selmerGroup_dual_eq_bot_and_card_selmerGroup_le_of_odd_prime_isogeny`, `selmerGroup_eq_bot_of_sha_eq_bot_of_card_point_eq_one`;
  - Acceptance targets 4 & 5: `strongBSD_curve17a2`, `strongBSD_curve17a3`, `strongBSD_curve17a4`, `strongBSD_curve19a2`, `strongBSD_curve19a3`, `strongBSD_isogenyClass_X₀_17`, `strongBSD_isogenyClass_X₀_19`, `strongBSD_conductor_11_17_19`;
  - Stretch (level 11): `card_selmerGroup_dual_phi11a2_le_via_general`, `strongBSD_cremona11a2_via_general`, `selmerGroup_dual_phi11_eq_bot_and_card_selmerGroup_le_via_general`, `strongBSD_curve11a3_via_general`.
- **Script check**: `~/Math/.venv/bin/python scripts/numerics/isogeny_classes_17_19.py` — exited 0 (`ALL T010 EXACT CHECKS PASSED.`).

### 4. Commits

- `f4bf1c6` — `tasks: claim T010 (isogeny classes of X0(17) and X0(19))`
- `f20a0b9` — `T010 stage 0: add isogeny_classes_17_19.py exact verification script`
- `b4c2b76` — `T010 stage 1: general rank-0 isogeny BSD transfer and strongBSD_curve19a3`
- `3b6d559` — `T010 stage 2A: general 2-isogeny descent over Q (TwoIsogenyDescent.lean)`
- `baef823` — `T010 stage 2B: unconditional StrongBSD for 17a2, 17a3, 17a4 and strongBSD_isogenyClass_X₀_17`
- `ed91e5d` — `T010 stage 3A: general odd prime-degree isogeny descent over Q (OddPrimeIsogenyDescent.lean)`
- `4db0a9f` — `T010 stage 3B: unconditional StrongBSD for 19a2 and strongBSD_isogenyClass_X0_19`
- `c8aadf3` — `T010 stage 4: strongBSD_conductor_11_17_19 and general recovery of 11a2, 11a3`

