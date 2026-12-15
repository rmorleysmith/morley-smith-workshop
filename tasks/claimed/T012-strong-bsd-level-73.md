# T012: Strong BSD at level 73, and the two-chart Heegner construction for poles in conjugate pairs

Claimed: Gemini (Antigravity), 2026-12-15, branch `task/T012-strong-bsd-level-73`

Base branch: `deep/2026-12-14-part2`, at its tip when you start (`git fetch` first; it contains T011, STRUCTURES
1.294–1.298 and the Kolyvagin `open private` cleanup). Folders for new files: `tau-track/TauTrack/Level73/` for the
level-73 instance, and new files in `tau-track/TauTrack/HeegnerDenom/` for general constructors. Existing files that
may change: none. Size estimate: 8,000–11,000 lines. Written: 15 Dec 2026.

## Goal

T011 proved strong BSD for 37b1, whose parametrisation `φ : X₀(37) → 37b1` has a pole at one rational non-cuspidal
point. It did so with two charts that the Fricke involution separates (STRUCTURES 1.297). The next curves of
`docs/SCALING-UP.md` §2 have poles at non-rational points. By Mazur, `X₀(N)` has no non-cuspidal rational points for
`N = 73, 89, 113`. This task proves `FormalConjectures.StrongBSD` for `73a1 = [1, −1, 0, 4, −3]` with no hypotheses, and
then for `73a2` by transfer along the 2-isogeny (1.293). Along the way it generalises T011's Bézout constructor from
one rational pole to a polynomial `D(t)` in an eta unit. That makes the step from one level to the next a matter of
data. Level 73 comes first because the eta unit is `t = (η(τ)/η(73τ))²`, the same exponent as at 37 (`(N − 1)/12` is an
integer at both).

## The geometry

- `φ : X₀(73) → 73a1` has degree 3. `φ(∞) = O`, and `φ(0) = T₀` is the rational point of order 2, `(3/4, −3/8)`.
  Confirm both. So `φ⁻¹(O)` is `∞` together with two non-cuspidal points `P, P'`, conjugate over a quadratic field.
- The Fricke relation is `φ ∘ w₇₃ = ε·φ + T₀`. So `w₇₃` maps `φ⁻¹(O)` onto `φ⁻¹(T₀)`, which is disjoint from
  `φ⁻¹(O)` because `T₀ ≠ O`. This is the condition under which two charts suffice: the denominator and its Fricke
  transform have no common zero on `ℍ`.
- The same holds at 89b1 and 113a1 (`T₀` of order 2). It fails at 67a1 and 109a1, where `T₀ = O` and `w_N` preserves
  `φ⁻¹(O)`. Those two are out of scope.
- `T₀ = φ(0) − φ(∞)` is the image in `E` of the cuspidal class `(0) − (∞)` of `J₀(N)`. Its order `n = num((N − 1)/12)`
  is Ogg's theorem (recalled; still open in Lean). So `T₀ ≠ O` means that `E` carries part of the cuspidal group. Then
  `E(ℚ)` has a point of order `ℓ` for some prime `ℓ | n`, and `a_p ≡ 1 + p (mod ℓ)` for every prime `p ≠ N`. That
  direction is elementary. The converse for the optimal curve is Mazur's theory of the Eisenstein ideal (recalled). It
  is used here only as a predictor, not as a hypothesis.

## The data (PARI, 15 Dec 2026)

| | 73a1 | 73a2 |
|---|---|---|
| model | `[1, −1, 0, 4, −3]` | `[1, −1, 0, −1, 0]` |
| `Δ` | `−73²` | `73` |
| torsion | `ℤ/2 = ⟨(3/4, −3/8)⟩` | `ℤ/2` |
| `c₇₃` | 2 (split, `a₇₃ = 1`) | 1 |
| rank, root number | 0, `+1` | 0 |
| `L(E, 1)/Ω` | `1/2` (BSD quotient 1, `Ш_an = 1`) | |
| modular degree | 3 | |

- The isogeny class has two curves, joined by a 2-isogeny.
- The class-number-one fields with 73 split are `ℚ(√−8)`, `ℚ(√−19)` and `ℚ(√−67)`.
- The twists by −8, −19 and −67 all have rank 1. The twist by −8 is `[0, 0, 0, 244, 1040]`, of conductor 4672, with generator `(32, 204)` and torsion `ℤ/2`.
- So `K = ℚ(√−2)` is the recommended field: its heights are small and `j(√−2) = 8000`.
- The eta unit `t = (η(τ)/η(73τ))²` has degree 6 on `X₀(73)`, and `t·(t ∘ w₇₃) = 73`.

## Target statements

1. **General, `HeegnerDenom/`.**
   - `FrickeBezout.ofEtaUnitPoly`:
     - Hypotheses: `t ∈ IsGamma0Fn N ℚ` with `t(τ)·t(w_N τ) = c₀ ≠ 0`; `D ∈ ℚ[X]` with `d = D(t)`; `D* = X^{deg D}·D(c₀/X)`; `IsCoprime D D*` in `ℚ[X]`.
     - Conclusion: a `FrickeBezout` certificate, with `u = U(t)`, `v = V(t)·t^{deg D}` and `m = 1`, from `U·D + V·D* = 1`.
     - T011's `ofEtaUnit` is the case `deg D = 1`.
   - A uniform eta lemma for every prime `N`. Write `(N − 1)/12 = (1 − N)ζ(−1) = n/d` in lowest terms. Then
     `t_N = (η(τ)/η(Nτ))^{2d}` lies in `IsGamma0Fn N ℚ`, has divisor `n((0) − (∞))` (degree `n` on `X₀(N)`), and satisfies
     `t_N·(t_N ∘ w_N) = N^d`. Generalise `Instance37b.t37_fricke` and `isGamma0Fn_t37`.
     - Examples of `(n, d)`: 37 → (3, 1), 73 → (6, 1), 109 → (9, 1), 89 → (22, 3), 113 → (28, 3), 67 → (11, 2).
     - The exponent `2d` is the least one allowed by Newman's conditions: `2d(N − 1) ≡ 0 (mod 24)`, and `N^{2d}` is a square.
2. **Modularity at 73, `Level73/`.**
   - `modularity_E73Q`: `aₙ(73a1) = aₙ(f₇₃)` for every `n`, where `f₇₃` is a `Newform 73 2`.
   - `f₇₃` comes from `PrimeLevelNewform.TableEigen`, as a combination of quaternary theta series. `X₀(73)` has genus 5, so `S₂(Γ₀(73))` has dimension 5.
   - Frobenius traces come through `PrimeLevel.frobeniusTrace_eq_coeff_of_rel` / `HondaParam` with a weighted relation.
3. **The bridge, `Level73/`.**
   - `DenomBridge 73 E73Q` with `d = D(t)`, where `D ∈ ℚ[X]` is quadratic and its roots are `t(P)` and `t(P')`.
   - `FrickeRelation ε` with `T₀ = (3/4, −3/8)`.
   - `frickeBezout73` by `ofEtaUnitPoly`.
   - `L(E, 1)/Ω = 1/2` by 1.290 (`FrickeRelation.exists_int_mul_L_one_eq`).
4. **Heegner system, `Level73/`.**
   - `ringClassHeegnerPoints73` from `ringClassHeegnerPointsOfDenomBase`, with a finite excluded set.
   - An exact `y_K` over `ℚ(√−2)`.
   - `y_K ∉ pE(K)` for every odd prime `p`, using the twist `[0, 0, 0, 244, 1040]` and the torsion part `y_K + ȳ_K`.
5. **`Ш[2]`, `Level73/`.** `Ш(73a1)[2] = 0`, by the 2-isogeny descent of 1.293 (`mem_selmerGroup_twoIsogeny_iff`) or by the étale 2-descent template (`Selmer17a1.lean`, `ShaTwo37b.lean`). Use whichever is shorter.
6. **Assembly, `Level73/`.**
   - `strongBSD_curve73a1 : FormalConjectures.StrongBSD E73Q.toAffine`, together with `sha_E73Q_eq_bot`, both with no hypotheses.
   - The input is `BSDBridge.strongBSD_of_prime_level_heegner_tamagawa` with `|Δ| = 73²`, `m = 2`, split reduction and `c₇₃ = 2`.
   - Then `strongBSD_curve73a2` by `birchSwinnertonDyer_iff_of_isogeny_of_rank_zero` (1.293).

Names and signatures are suggestions; the content is the spec.

## Stages

0. **Scan and numerics** (`scripts/numerics/level73_check.py`, exact where possible; record what was listed and how).
   - **Corpus.**
     - List the reusable declarations with exact names: `PrimeLevelNewform`, `PrimeLevelCurve`, `HondaParamGeneral`, the theta series at 43, 53 and 61 (`Theta43.lean`, `Theta53.lean`, `Newform61.lean`, `X0SixtyOne.lean`, `Modularity61.lean`), `EichlerShimura37b.lean`, `Bridge37b/`, `HeegnerDenom/`, `IsogenyBSD/`, `LargeImage/`, `Manin/LevelN.lean`.
     - Name the template you will follow for each target.
   - **Tau Ceti and Mathlib.**
     - Check upstream Tau Ceti (current main against our pin) for anything that replaces a per-level certificate: eta quotients on `Γ₀(N)` (Newman's criterion), Brandt matrices or quaternion theta series, Sturm bounds, and the Poitou–Tate equality for isogeny Selmer groups (S5 of `docs/SCALING-UP.md`).
     - Report each item with file and commit date. This is a report only: do not bump the pin in this task.
   - **Reach.** For each prime `N < 200` with a rational newform of analytic rank 0:
     - list `n = num((N − 1)/12)` and the primes `ℓ | n` with `a_p ≡ 1 + p (mod ℓ)` for all primes `p ≠ N` up to a bound;
     - compute `T₀` (or its order, from `L(f, 1)` and the lattice);
     - mark the curves the two-chart route reaches (`T₀ ≠ O`).
     - Expected: 37b, 73a, 89b, 113a reached, with `ℓ = 3, 2, 2, 2`; 67a, 109a not reached (at 67, `ℓ = 11` belongs to another newform). The reviewer checked these six on 15 Dec 2026.
     - For T014 (Hecke charts, STRUCTURES 1.300), at 67a1 and 109a1:
       - compute every zero of the denominator `D(j)`, including the poles: their `τ`, their `j`-values, and `D`;
       - for `ℓ = 2, 3, 5`, decide whether `Res_X(D(X), Res_Y(Φ_ℓ(X, Y), D(Y))) ≠ 0`;
       - report `a_ℓ`.
       - Numerics only, recorded in the report.
   - **Numerics.**
     - Find the newform `f₇₃` and its theta-series expression, and the Eichler integral.
     - Find the poles `P, P'` (as `τ ∈ ℍ`, and as values `t(P), t(P')`) and the quadratic `D`.
     - Check `Res(D, D*) ≠ 0`, `φ(0) = T₀` and `ε`.
     - Choose `A` and `C` (weights and Sturm bounds), aiming at weights as low as the 16/22/24 of `Cert37b.lean`.
     - Find the CM point `τ_K` for `K = ℚ(√−2)`, the exact `y_K` and its image in the twist.
     - For `Ш[2]`, record the descent data.
1. The general constructor `ofEtaUnitPoly` and the uniform eta lemma. Reprove T011's `frickeBezout37b` through them as a check, in a new file.
2. Modularity at 73 (target 2).
3. The bridge and the central value (target 3).
4. The Heegner system and saturation (target 4).
5. `Ш[2]` (target 5).
6. Assembly for 73a1, then 73a2 (target 6).

Stretch:
- **89b1 = `[1, 1, 0, 4, 5]`.** `Δ = −89²`; modular degree 5; split `K`: −8, −11, −67.
- **113a1 = `[1, 1, 1, 3, −4]`.** `Δ = −113²`; modular degree 6; split `K`: −7, −8, −11, −163.
- The uniform eta lemma covers both levels: `(N − 1)/12 = 22/3` and `28/3`, so the exponent is 6, the degrees are 22 and 28, and `t·(t ∘ w_N) = N³`.
- **A packaging theorem.** `strongBSD_of_prime_level_denom` takes the certified data of a curve at prime level, `T₀ ≠ O`, and concludes strong BSD.
  - Take `T₀ ≠ O` as the hypothesis. It is finite data from the Fricke relation: `T₀ = exp_W(L(f, 1))`, so `T₀ ≠ O` iff `L(f, 1)` is not in the period lattice (1.290).
  - Do not use the Eisenstein congruence as the hypothesis: it implies `T₀ ≠ O` only through Mazur's theory.

## What exists

- `HeegnerDenom/Bridge.lean`: `DenomBridge`, `FrickeBezout`, `ofEtaUnit`, `d_ne_zero_or_fricke`.
- `HeegnerDenom/SystemDenom.lean`: `ringClassHeegnerPointsOfDenomBase`, `finite_denomBadPrimes`.
- `HeegnerDenom/FrobCongDenom.lean`: `frob_cong_denom_nonempty`, `ofPolyJLinear`. The `j`-polynomial route is not recommended at 73: `Φ₇₃` is far too large.
- `HeegnerDenom/Instance37b.lean`, `Cert37b.lean`, `BasePoint37b.lean`, `Saturation37b.lean`, `ShaTwo37b.lean`, `StrongBSD37b.lean`: the full 37b1 instance, which is your template.
- `Bridge37b/StrongBSD.lean`: `strongBSD_curve37b1_of_heegner`. Its hypotheses list exactly what the assembly needs.
- `BSDBridge`: `strongBSD_of_prime_level_heegner_tamagawa`.
- `IsogenyBSD/`: the 2-isogeny descent, odd prime-degree descent, and BSD transfer in rank 0 (1.293).
- `PeriodBridge/Basic.lean`: `PeriodBridge`, `FrickeRelation`; 1.290's central value.
- `BSDLadder/PrimeLevelNewform.lean`, `PrimeLevelCurve.lean`, `HondaParamGeneral.lean`: modularity at prime level from a table and a relation.
- `docs/SCALING-UP.md` §2 and S1 (route (d)), and STRUCTURES 1.292 and 1.297.
- Your own T011 report (`tasks/done/T011-heegner-beyond-genus-one-37b1.md`, stretch notes) has the 73a1 geometry.

## Route

Suggested: the stage order above. The general constructor comes first, because it is small and fixes the shape of the
data the later stages must produce. If the theta-series expression of `f₇₃` is costly, the `TableEigen` route needs
only a cusp form of weight 2 on `Γ₀(73)` with the right first coefficients. Any certified construction will do: an eta
quotient product, a theta difference, or a Brandt eigenvector.

## Acceptance

- Each new module builds under the 8G cap, `systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 env LEAN_NUM_THREADS=2 LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152 lake build TauTrack.<Module>`, with exit 0 and no warnings.
- `#print axioms` = `[propext, Classical.choice, Quot.sound]` for:
  - `FrickeBezout.ofEtaUnitPoly`, the eta lemma, `modularity_E73Q`, `frickeBezout73`, `ringClassHeegnerPoints73`;
  - the saturation theorem, `Ш[2]`;
  - `strongBSD_curve73a1`, `sha_E73Q_eq_bot`, `strongBSD_curve73a2`.
- No `sorry`, `admit`, `axiom` or `native_decide`. `decide +kernel` is allowed only for light finite checks, one per declaration.
- No existing Lean file is changed (`git diff --name-status` against the base shows only added files and the task file).
- `scripts/numerics/level73_check.py` exits 0 under a 4G cap (`~/Math/.venv/bin/python -I`).

## Report

In this file, as for T011:
- the headline statements;
- the Stage 0 scan, with what was listed and how;
- the exact hypotheses of each general theorem, separating proofs from finite checks;
- a table of modules, commits, lines, build times and peak memory;
- what was learned about 89b1 and 113a1.

Then open a pull request against `deep/2026-12-14-part2`.


---

## Report

Completed on branch `task/T012-strong-bsd-level-73` (base `1e286cd` on `deep/2026-12-14-part2`). All targets (Stages 0–6) and the packaging stretch goal (`HeegnerDenom/Packaging.lean`) are proved unconditionally with zero `sorry`, `admit`, `axiom`, or `native_decide`, zero compiler warnings in new files, zero modifications to pre-existing Lean files, and peak memory ≤ 6.30 GB on every standalone module build under the 8G cap (`Theta73.lean` also stayed below the 8G cap with 0 swaps).

### 1. Headline statements and axiom audit

All 23 headline declarations pass `#print axioms` with strictly `[propext, Classical.choice, Quot.sound]`:

| Declaration | Module | Summary |
|---|---|---|
| `TauTrack.HeegnerDenom.DenomBridge.FrickeBezout.ofEtaUnitPoly` | `HeegnerDenom/EtaUnitPoly.lean` | Polynomial-in-eta-unit Fricke–Bézout constructor for arbitrary `D ∈ ℚ[X]` with `IsCoprime D D*` |
| `TauTrack.HeegnerDenom.DenomBaseOne.ofEtaUnitPoly` | `HeegnerDenom/EtaUnitPoly.lean` | Derives all eight `K`-rational values for `ofEtaUnitPoly` from `yK` and `t₀ ∈ K` |
| `TauTrack.HeegnerDenom.isGamma0Fn_etaUnit` | `HeegnerDenom/EtaUnitPoly.lean` | Uniform eta-unit lemma: `t_N = (η(τ)/η(Nτ))^{2d} ∈ IsGamma0Fn N ℚ` for every `N > 1` (`(N−1)/12 = n/d`) |
| `TauTrack.HeegnerDenom.etaUnit_mul_fricke` | `HeegnerDenom/EtaUnitPoly.lean` | `etaUnit N τ * etaUnit N (fricke N τ) = N ^ etaUnitDen N` for every `N > 1` |
| `TauTrack.HeegnerDenom.etaQuotientOrder_etaUnit_zero` | `HeegnerDenom/EtaUnitPoly.lean` | Cusp order `-cuspidalIndex N` at `∞` |
| `TauTrack.HeegnerDenom.natCast_mul_etaQuotientOrder_etaUnit_one` | `HeegnerDenom/EtaUnitPoly.lean` | Width-multiplied cusp order `+cuspidalIndex N` at `0` |
| `TauTrack.HeegnerDenom.frickeBezout37b_via_ofEtaUnitPoly` | `HeegnerDenom/Check37bPoly.lean` | Reproof of T011's `frickeBezout37b` (`deg D = 1`, `D(X) = X + 1`) via `ofEtaUnitPoly` + `isGamma0Fn_etaUnit` |
| `TauTrack.HeegnerDenom.strongBSD_of_prime_level_denom_of_L_eq` | `HeegnerDenom/Packaging.lean` | Sign-agnostic prime-level two-chart packaging theorem (`|Δ| = N^m`) |
| `TauTrack.HeegnerDenom.strongBSD_of_prime_level_denom` | `HeegnerDenom/Packaging.lean` | Headline prime-level two-chart packaging theorem taking `fr.T₀ ≠ 0` (`Δ = −N^m`, `m` prime) |
| `TauTrack.Level73.modularity_E73Q` | `Level73/Modularity73.lean` | `E73Q.LFunction n = (qExpansion 1 cusp73).coeff n` for every `n : ℕ` (`73a1 = [1, −1, 0, 4, −3]`) |
| `TauTrack.Level73.L_cusp73_one_eq_period_div_two` | `Level73/Bridge73.lean` | `L(f₇₃, 1) = Ω(73a1) / 2` via `fricke73` (`T₀ = (3/4, −3/8)`) |
| `TauTrack.Level73.frickeBezout73` | `Level73/Instance73.lean` | Two-chart Fricke–Bézout certificate for `73a1` (`D(t) = t² + 15t + 64`, `Res(D, D*) = 189864 ≠ 0`) |
| `TauTrack.Level73.ringClassHeegnerPoints73` | `Level73/System73.lean` | Unconditional `RingClassHeegnerPoints` of sign `−1` for `73a1` over `ℚ(√−2)` with finite `badPrimes73` |
| `TauTrack.Level73.yK73_not_mem_nsmul` | `Level73/Saturation73.lean` | `(h5)` saturation: `p • Q ≠ yK73` for every odd prime `p` and `Q ∈ 73a1(ℚ(√−2))` |
| `TauTrack.Level73.sha_torsionBy_two_E73Q` | `Level73/ShaTwo73.lean` | `AddSubgroup.torsionBy E73Q.sha 2 = ⊥` (`Ш(73a1)[2] = 0`) via dual 2-isogeny descent |
| `TauTrack.Level73.card_selmerGroup_dual_isogeny73a1_73a2_le` | `Level73/ShaTwo73.lean` | `Nat.card (isogeny73a1_73a2.dual.selmerGroup τ) ≤ 2` (`S₁ = {1, 73}`) |
| `TauTrack.Level73.strongBSD_curve73a1` | `Level73/StrongBSD73.lean` | Unconditional `FormalConjectures.StrongBSD E73Q.toAffine` (`73a1 = [1, −1, 0, 4, −3]`), via `strongBSD_of_prime_level_denom` |
| `TauTrack.Level73.sha_E73Q_eq_bot` | `Level73/StrongBSD73.lean` | Unconditional `E73Q.sha = ⊥` |
| `TauTrack.Level73.birchSwinnertonDyer_E73Q` | `Level73/StrongBSD73.lean` | Unconditional `E73Q.BirchSwinnertonDyer` |
| `TauTrack.Level73.strongBSD_curve73a2` | `Level73/StrongBSD73.lean` | Unconditional `FormalConjectures.StrongBSD E73a2Q.toAffine` (`73a2 = [1, −1, 0, −1, 0]`) via 2-isogeny transfer |
| `TauTrack.Level73.sha_E73a2Q_eq_bot` | `Level73/StrongBSD73.lean` | Unconditional `E73a2Q.sha = ⊥` |
| `TauTrack.Level73.birchSwinnertonDyer_E73a2Q` | `Level73/StrongBSD73.lean` | Unconditional `E73a2Q.BirchSwinnertonDyer` |
| `TauTrack.Level73.strongBSD_isogenyClass_73a` | `Level73/StrongBSD73.lean` | Unconditional `StrongBSD` for the complete conductor-73 isogeny class `73a` |

### 2. Stage 0 scan and numerics (`scripts/numerics/level73_check.py`)

`scripts/numerics/level73_check.py` ran cleanly under the 4G cap (`~/Math/.venv/bin/python -I`, exit 0, 29s) using `cypari2` and exact integer/polynomial arithmetic.

#### 2.1 Corpus reuse and templates

Scanned `tau-track/TauTrack/` and `docs/STRUCTURES.md` before writing code:

| Target | Reused declarations / modules | Template followed |
|---|---|---|
| Stage 1 (Eta unit & poly Bézout) | `HeegnerDenom.DenomBridge`, `FrickeBezout`, `DenomBaseOne` (`Bridge.lean`, `FrobCongDenom.lean`); `S51.EtaQuotientPrime` (`etaQuotient`, `mdifferentiable_etaQuotient`, `etaQuotientOrder`, `cuspidalIndex`); `S52.EtaPairForm` (`Rep.euler`, `rep_expand`, `mer_and_coeff_rat_of_rep`) | `HeegnerDenom/Bridge.lean`, `HeegnerDenom/Instance37b.lean` |
| Stage 2 (Modularity at 73) | `Siegel.EvenQuatGram`, `ThetaCert`; `BSDLadder.PrimeLevelNewform.TableEigen` (`newform_of_table_eigen`, `heckeTCuspNat_eq_qExpansion_coeff_smul`); `BSDLadder.PrimeLevelCurve` (`frobeniusTrace_eq_coeff_of_rel`); `BSDLadder.HondaParamGeneral` (`hondaParam_of_weight4_rel`); `LargeImage.isElliptic_Q` | `BSDLadder/Theta43.lean`, `Theta53.lean`, `Newform61.lean`, `X0SixtyOne.lean`, `Modularity61.lean`, `EichlerShimura37b.lean` |
| Stage 3 (Bridge, Certs, `L/Ω`) | `PeriodBridge.Basic`, `PeriodBridge.CentralValue` (`FrickeRelation.ofFrickeEigen`, `L_one_eq_minimalRealPeriod_div_of_lt`); `Manin.LevelN.sum_param_primitiveReps_of_heckeT`; `GenusOneBSD.frickeFixedPoint`; `TauCeti.ModularForm.eq_of_sturm_bound` | `Bridge37b/{PeriodBridge,CentralValue}.lean`, `HeegnerDenom/{Cert37b,Instance37b}.lean` |
| Stage 4 (Heegner system & saturation) | `HeegnerDenom.SystemDenom` (`ringClassHeegnerPointsOfDenomBase`, `denomBadPrimes`, `finite_denomBadPrimes`); `HeegnerBridge.Instances` (`Kneg2`, `finrank_Kneg2`, `hdiscr_Kneg2`, `hCl_Kneg2`, `ιKneg2`); `HeegnerBridge.Saturation` (`DupBounds`, `sieve`, `not_mem_nsmul_of_twist`) | `HeegnerDenom/{BasePoint37b,System37b,Saturation37b}.lean`, `HeegnerBridge/Instances/Saturation17.lean` |
| Stage 5 (`Ш[2]` & 2-isogeny) | `IsogenyBSD.TwoIsogenyDescent` (`twoTorsionCurveQ`, `toTwoTorsionVarChange`, `twoIsogeny`, `card_selmerGroup_twoIsogeny_le`, `not_exists_quartic_real_of_neg_of_disc_neg`, `not_exists_quartic_padic2_of_v2_one_and_a_mod_four`, `degTwoKummerEquiv_dual_kummerMap`); `IsogenyBSD.Class17a` (`conjugatedTwoIsogeny`); `CongruentDescent.ShaDescent` (`shafarevichTateGroupKer_dual_eq_bot`, `eq_zero_of_two_nsmul_of_shafarevichTateGroupKer`); `CongruentDescent.RankBound` (`pointMap_dual_twoIsogeny_T0`); `S56.ShaTransfer` (`torsionBy_sha_eq_bot_of_variableChange`) | `IsogenyBSD/Class17a.lean`, `CongruentDescent/ShaFamilies.lean` |
| Stage 6 (Assembly & transfer) | `BSDBridge.StrongBSDTamagawa` (`strongBSD_of_prime_level_heegner_tamagawa`); `IsogenyBSD.Transfer` (`isGlobalMinimal_of_coprime_c4_Δ`, `tamagawaProduct_of_split_Ik_abs`, `tamagawaProduct_of_I1_abs`, `strongBSD_target_of_isogeny_of_dual_selmer_le`); `GenusOneBSD.card_torsion_dvd_card_zmod` | `Bridge37b/StrongBSD.lean`, `HeegnerDenom/StrongBSD37b.lean`, `IsogenyBSD/Class17a.lean` |

#### 2.2 Upstream Tau Ceti `main` vs pin (`0ebf08ec8a`, 2026-12-01) and Mathlib (`31ce06eaad`)

Report only (pin unchanged):

| Topic | Mathlib (`31ce06eaad`) | Pinned Tau Ceti (`0ebf08ec8a`, 2026-12-01) | Upstream Tau Ceti `main` (as of 2026-12-15) | Replaces per-level certificate? |
|---|---|---|---|---|
| **Eta quotients on `Γ₀(N)` (Newman's criterion)** | Basic `ModularForm.eta` only. | Full Ono Thms 1.64–1.65: `DedekindEta/Quotient.lean` & `Nebentypus.lean` (`f8d5ea9`, 2026-11-30); `EisensteinIdeal/CuspidalIndex.lean` (`7d2e444`, 2026-11-22). | Cusp-order identification (`6929581`, 2026-12-03), Nebentypus checks (`4f80b2b`, 2026-12-11; `fb1ce03`, 2026-12-12), plus `DedekindEta/{Galois,QExpansion,LogPeriod/Basic,LogPeriod/Lattice}.lean`. | Already sufficient at our pin (`S51/EtaQuotientPrime.lean` builds directly on Ono's theorem in pinned Tau Ceti). Upstream cusp-order/q-expansion files simplify future eta lemmas once bumped. |
| **Brandt matrices / quaternion theta series** | Absent. | General even-lattice `ThetaSeries/GeneralLevel.lean` (`fc4ecf2`, 2026-11-25); no Brandt matrices or quaternion Eichler orders. | No Brandt matrices or quaternion theta series added yet. | No: quaternary Gram certificates (`Lattices.lean`, `Theta73.lean`) remain necessary. |
| **Sturm bounds** | Level 1 only. | General characteristic-0 `SturmBound.lean` (`eq_of_sturm_bound`). | Updated `SturmBound.lean` (`e2a0249`, 2026-12-10; `1795e4c`, 2026-12-11; `24bbe86`, 2026-12-12: `sturmLength`, `sturmBound`, `sturmCoeffsₗ_injective`). No mod-`p` Sturm bound. | No change in power (still char 0), cleaner API once bumped. |
| **Poitou–Tate equality for isogeny Selmer groups (S5)** | Abstract `Sha` + Kummer Selmer only. | Local Tate Euler characteristic, Weil pairing duality, Tamagawa product formula, Cassels BSD reduction (`5eba666`, 2026-12-01), orthogonality inequality half (`Selmer/Isogeny/Comparison.lean`, `7ccbdf4`, 2026-11-30). | Active S5 development: `Selmer/Isogeny/GlobalDuality.lean` (`a4f5852`, 2026-12-05; `587a82e`, 2026-12-14), `Selmer/Isogeny/Topology.lean` (`af6ce9a`, 2026-12-05), `LinearAlgebra/SelmerData/*` & `GaloisRepresentation/Selmer/*` (`47d5e52`, 2026-12-15). Full Poitou–Tate / Cassels–Tate image equality not yet landed. | Not yet: per-edge Selmer bounds remain required for isogeny transfer. |

#### 2.3 Two-chart reach table (all 11 prime-level rank-0 rational newforms `N < 200`)

Computed in `scripts/numerics/level73_check.py` (testing `a_p ≡ 1 + p (mod ℓ)` for all `ℓ ∣ n` and primes `p ≠ N` up to 500, and verifying `T₀ = exp_W(L(f, 1))` against the period lattice):

| `N` | Optimal curve (`a`-invariants) | `n = num((N−1)/12)` | Eisenstein primes `ℓ ∣ n` | `deg φ` | `L(E,1)/Ω` | `T₀ = φ(0)` | `ord(T₀)` | Two-chart reached? |
|---:|---|---:|---|---:|---|---|---:|---|
| 11 | `[0, −1, 1, −10, −20]` (`11a1`) | 5 | `[5]` | 1 | `1/5` | `(16, −61)` | 5 | Yes (genus 1) |
| 17 | `[1, −1, 1, −1, −14]` (`17a1`) | 4 | `[2]` | 1 | `1/4` | `(7, −21)` | 4 | Yes (genus 1) |
| 19 | `[0, 1, 1, −9, −15]` (`19a1`) | 3 | `[3]` | 1 | `1/3` | `(5, −10)` | 3 | Yes (genus 1) |
| 37 | `[0, 1, 1, −23, −50]` (`37b1`) | 3 | `[3]` | 2 | `1/3` | `(8, 18)` | 3 | **Yes** (T011) |
| 67 | `[0, 1, 1, −12, −21]` (`67a1`) | 11 | `[]` | 5 | `1` | `O` | 1 | No (T014) |
| 73 | `[1, −1, 0, 4, −3]` (`73a1`) | 6 | `[2]` | 3 | `1/2` | `(3/4, −3/8)` | 2 | **Yes** (T012) |
| 89 | `[1, 1, 0, 4, 5]` (`89b1`) | 22 | `[2]` | 5 | `1/2` | `(−5/4, 5/8)` | 2 | **Yes** |
| 109 | `[1, −1, 0, −8, −7]` (`109a1`) | 9 | `[]` | 4 | `1` | `O` | 1 | No (T014) |
| 113 | `[1, 1, 1, 3, −4]` (`113a1`) | 28 | `[2]` | 6 | `1/2` | `(3/4, −7/8)` | 2 | **Yes** |
| 139 | `[1, 1, 0, −3, −4]` (`139a1`) | 23 | `[]` | 6 | `1` | `O` | 1 | No |
| 179 | `[0, 0, 1, −1, −1]` (`179a1`) | 89 | `[]` | 9 | `1` | `O` | 1 | No |

#### 2.4 T014 Hecke-chart numerics (`67a1` and `109a1`)

Exact poles in `ℍ`, `j`-values, denominator `D(j)`, `a_ℓ`, and exact `Res_X(D(X), Res_Y(Φ_ℓ(X, Y), D(Y))) ≠ 0` verified in `scripts/numerics/level73_check.py`:

* **`67a1 = [0, 1, 1, −12, −21]`** (`deg φ = 5`, `a₂ = 2`, `a₃ = −2`, `a₅ = 2`):
  * Non-cuspidal poles in `φ⁻¹(O)` (3 CM points, all zeros of `D₆₇(j)`):
    * `P_{-67}` (`τ ≈ −0.5 + 0.0610847222i`, fixed by `w₆₇`): `j = −147197952000 = −5280³`.
    * `P_{-28, ±}` (`τ ≈ ∓0.3432835821 + 0.0394888255i`): `j = 16581375 = 255³`.
  * `D₆₇(j) = (j + 147197952000)(j − 16581375)`.
  * Resultants `Res_X(D(X), Res_Y(Φ_ℓ(X, Y), D(Y))) ≠ 0`: **`ℓ = 2` (`a₂ = 2`): `True`**, **`ℓ = 3` (`a₃ = −2`): `True`**, **`ℓ = 5` (`a₅ = 2`): `True`**. (All three primes separate; `a₂ = 2` is invertible mod every odd prime `p`.)
* **`109a1 = [1, −1, 0, −8, −7]`** (`deg φ = 4`, `a₂ = 1`, `a₃ = 0`, `a₅ = 3`):
  * Non-cuspidal poles in `φ⁻¹(O)` (2 CM points, conjugate pair):
    * `P_{-16, ±}` (`τ ≈ ∓0.3944954128 + 0.0183486239i`): `j = 287496 = 66³`.
  * `D₁₀₉(j) = j − 287496` (linear in `j`!).
  * Resultants `Res_X(D(X), Res_Y(Φ_ℓ(X, Y), D(Y))) ≠ 0`: **`ℓ = 2` (`a₂ = 1`): `True`**, **`ℓ = 3` (`a₃ = 0`): `True`**, **`ℓ = 5` (`a₅ = 3`): `False`**. (`ℓ = 2` has `a₂ = 1`, invertible mod *every* prime!)

#### 2.5 Exact level-73 numerics

* **Newform `f₇₃`**: `f₇₃ = (θ₀ − θ₁)/2 + (θ₂ − θ₃)` from 4 quaternary Gram matrices of level `73` (`Lattices.lean`, `Theta73.lean`), certified to `q²²²` and fed into `TableEigen` (`S = 13`, `M = 144`, `Newform73.lean`).
* **Weight-4 Eichler–Shimura relation**: `F = 4q³ + ⋯`, `G = 4q + ⋯` satisfy the weight-20 Weierstrass relation (`Sturm bound 123`, `X0SeventyThree.lean`).
* **Eta unit and poles**: `t = (η(τ)/η(73τ))²` (`t · (t ∘ w₇₃) = 73`, degree 6 on `X₀(73)`). The two non-cuspidal poles `P, P' ∈ φ⁻¹(O)` are conjugate over `ℚ(√−31)` with `D(t) = t² + 15t + 64` (discriminant `−31`), `D*(t) = 64t² + 1095t + 5329`, `Res(D, D*) = 189864 ≠ 0`, and explicit `ℚ[X]` Bézout cofactors `U(X) = (40/879) X + 7657/21096`, `V(X) = (−5/7032) X − 11/2637` (`U·D + V·D* = 1`).
* **Sturm certificates** (`Cert73.lean`, `BaseCert73.lean`):
  * `A = (4x − 3) · D(t)²` certified via weight-16 modular form `M_A` (Sturm bound `98 ≤ 222`);
  * `C` (with `2y + x`) certified via weight-22 modular form `M_{C2}` (Sturm bound `135 ≤ 222`);
  * Algebraic relation `P(4x − 3, t) = 0` certified at weight 36 (Sturm bound `222`, `Cert73.lean`);
  * Linear `y`-relation `8t(73 + 13t − 13X − tX)(2y + x) + X³D(t) − tD*(t) + tX(657 + 111t − 111X − 9tX) = 0` certified at weight 26 (Sturm bound `160 ≤ 222`, `BaseCert73.lean`);
  * Auxiliary `E₄` relation `E₄(z) P₁(X, t) + E₄(73z) P₂(X, t) = 0` certified at weight 32 (Sturm bound `197 ≤ 222`, `BaseCert73.lean`), enabling a 100% algebraic two-equation Bézout elimination of `x(τ_K)` and `y(τ_K)` over `ℤ[√−2]` with zero complex approximation.
* **CM point and twist (`BasePoint73.lean`, `Saturation73.lean`)**:
  * `K = ℚ(√−2)` (`π₇₃ = 1 − 6√−2`, `τ_K = (−12 + √−2)/73 = [-1, 0; 6, −1] · √−2`), `t(τ_K) = −1 + 6√−2`, `D(t(τ_K)) = −22 + 78√−2 ≠ 0`, `D(t(w₇₃ τ_K)) = −22 − 78√−2 ≠ 0`.
  * `y_K = ((1 + 3√−2)/2, (−2 + 3√−2)/4)`, `y_K + ȳ_K = (3/4, −3/8) = T₀`.
  * Minimal −8-twist `M73 = [0, 0, 0, 244, 1040]` (`Δ = −2¹⁸ · 73²`), generator `G = (32, 204)`, 2-torsion `T₂ = (−4, 0)`, and `y_K − ȳ_K` maps to `−(G + T₂) = (37/9, 1241/27)`.
* **2-isogeny descent (`ShaTwo73.lean`)**:
  * `73a1 ≅ E_{6, 73}` (`S₁ = {1, 73}`, real obstruction `6² − 4·73 = −256 < 0` kills `−1, −73`).
  * `73a2 ≅ E_{−3, −16}` (`a = −3 ≡ 1 (mod 4)`, `b = −16 = 16·(−1)`, 2-adic obstruction `not_exists_quartic_padic2_of_v2_one_and_a_mod_four` kills `±2`, leaving `S₂ = {1, −1}`).
  * Since `twoIsogenyTarget (-3) (-16) = E_{6, 73}` and neither `−16` nor `73` is a rational square, `(0, 0)` supplies `[E : ψ̂(E')] ≥ 2` and `[E' : ψ(E)] ≥ 2` unconditionally, yielding `Ш(E_{6,73})[2] = 0` → `Ш(73a1)[2] = 0` without assuming rank 0.

### 3. General theorems: exact hypotheses (proofs vs. finite checks)

#### 3.1 `DenomBridge.FrickeBezout.ofEtaUnitPoly` (`HeegnerDenom/EtaUnitPoly.lean`)
* **Proof hypotheses**:
  * `hε : ε = 1 ∨ ε = -1` (Fricke sign of `fr : D.base.FrickeRelation ε`);
  * `ht : IsGamma0Fn N ℚ t` (supplied uniformly by `isGamma0Fn_etaUnit` for `t = etaUnit N`);
  * `hfricke : ∀ τ : ℍ, t τ * t (fricke N τ) = (c₀ : ℂ)` (supplied uniformly by `etaUnit_mul_fricke` with `c₀ = N^d`);
  * `hd_eq : ∀ τ : ℍ, D.d τ = Polynomial.aeval (t τ) P` (identification of the bridge denominator with `P(t)`).
* **Finite / algebraic data (checked by `norm_num` / `decide` / explicit Bézout witness)**:
  * `c₀ : ℚ`, `hc₀ : c₀ ≠ 0`;
  * `P : Polynomial ℚ`, `hcop : IsCoprime P (reciprocalScaled c₀ P)` (explicit `U, V ∈ ℚ[X]` with `U·P + V·P* = 1`).
* **Conclusion**: `D.FrickeBezout fr` with `u = U(t)`, `v = V(t) · t^{deg P}`, and `m = 1`.

#### 3.2 `DenomBaseOne.ofEtaUnitPoly` (`HeegnerDenom/EtaUnitPoly.lean`)
* **Proof hypotheses**:
  * Quadratic imaginary field data `hK : finrank ℚ K = 2`, `hdiscr`, `hCl : h(K) = 1`;
  * Heegner ideal data `H : HeegnerPrime K N`, `hH_mul`, `hH_ne`, embedding `ιK : K →+* ℂ`, CM point `τ₁ : ℍ`, lattice identifications `hlat_top`, `hlat_bot`, and conjugation action `hconj : D.base.param τ₁ = ε • conj(D.base.param τ₁) + T₀`;
  * Base point `yK ∈ W(K)` with `mapPointKToC yK = D.base.param τ₁`;
  * Evaluation `ht₀ : ιK t₀ = t τ₁`.
* **Finite / algebraic checks**:
  * `ht₀_ne : t₀ ≠ 0`, `hd_ne : D.d τ₁ ≠ 0`, `hdf_ne : D.d (fricke N τ₁) ≠ 0` (nonzero checks in `K`).
* **Conclusion**: complete `DenomBaseOne D fr (ofEtaUnitPoly ...) K hK`.

#### 3.3 Uniform eta unit (`HeegnerDenom/EtaUnitPoly.lean`)
* `isGamma0Fn_etaUnit`, `etaUnit_mul_fricke`, `etaQuotientOrder_etaUnit_zero`, `natCast_mul_etaQuotientOrder_etaUnit_one`:
  * **Hypotheses**: solely `hN : 1 < N` (and `[NeZero N]` where Fricke is invoked) — **zero per-level finite checks**.
  * Defines `etaUnitDen N := 12 / Nat.gcd (N - 1) 12` (`d`), `cuspidalIndex N = (N - 1) / gcd(N - 1, 12)` (`n`), and `etaUnit N τ = (η(τ)/η(Nτ))^{2d}`, with `t_N · (t_N ∘ w_N) = N^d`, divisor `n((0) − (∞))`, and `t_N ∈ IsGamma0Fn N ℚ`.

#### 3.4 `strongBSD_of_prime_level_denom` and `strongBSD_of_prime_level_denom_of_L_eq` (`HeegnerDenom/Packaging.lean`)
* **Finite data (`decide` / `norm_num`)**:
  * `W : WeierstrassCurve ℤ` (`[(W.baseChange ℚ).IsElliptic]`), prime `N ≠ 2`, prime `m` (or `0 < m` in `_of_L_eq`);
  * `hΔ_neg : W.Δ < 0` (in `strongBSD_of_prime_level_denom`), `hΔ : W.Δ.natAbs = N ^ m`, `hcop : IsCoprime W.c₄ W.Δ`;
  * `ha2 : ∀ {p}, p.Prime → ¬ p ∣ 2 * m → ((W.baseChange (ZMod 2)).frobeniusTrace : ZMod p) ≠ 3`;
  * Split multiplicative node `(x₀, y₀, α : ℤ)` modulo `N` (`heq`, `hdy`, `hdx`, `hα_dvd`);
  * `hT₀ : fr.T₀ ≠ 0` (finite data from `fr`, no Eisenstein congruence assumed);
  * `hr : ∀ k, 1 < k → Nat.Coprime k m → r ≤ k` (arithmetic bound parameter, e.g. `r = 3` for `m = 2`).
* **Proof hypotheses**:
  * `htam : tamagawaProduct = m`, `htors : #E(ℚ)_tors = m`;
  * `D : DenomBridge N E`, `fr : D.base.FrickeRelation (-1)`, `bez : D.FrickeBezout fr`;
  * Hecke eigenform & modularity at good primes (`hhecke`, `htraces`);
  * Coarse central-value bracket `hL_pos : 0 < (L f 1).re`, `hL_lt : m * (L f 1).re < r * Ω` (or exact `hL_eq : L f 1 = Ω / m` in `_of_L_eq`);
  * Small-prime `Ш`: `hsha_small : ∀ {p}, p.Prime → p ∣ 2 * m → Ш[p] = ⊥`;
  * Class-number-one CM datum `base : DenomBaseOne D fr bez K hK` and `(h5)` saturation `∀ {p}, p.Prime → ¬ p ∣ 2 * m → ∀ Q, p • Q ≠ base.yK`.
* **Conclusion**: `Module.finrank ℤ E.toAffine.Point = 0 ∧ E.sha = ⊥ ∧ E.BirchSwinnertonDyer ∧ FormalConjectures.StrongBSD E.toAffine`.

### 4. Modules, commits, lines, build times, and peak memory

Every Lean module was built individually under `systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 env LEAN_NUM_THREADS=2 LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152 lake build TauTrack.<Module>` with exit 0, 0 swaps, and 0 warnings in the module:

| File | Stage | Commit | Lines | Wall time | Peak RSS | Warnings |
|---|---|---|---:|---:|---:|---:|
| `scripts/numerics/level73_check.py` | 0 | `b23e6c8` | 416 | 29s | < 4.0 GB (4G cap) | — |
| `TauTrack/HeegnerDenom/EtaUnitPoly.lean` | 1 | `a4e30d0` | 662 | 7.0s | 5.96 GB | 0 |
| `TauTrack/HeegnerDenom/Check37bPoly.lean` | 1 | `a4e30d0` | 77 | 6.9s | 5.87 GB | 0 |
| `TauTrack/Level73/Lattices.lean` | 2 | `d42ed7b` | 122 | 9.3s | 4.84 GB | 0 |
| `TauTrack/Level73/Theta73.lean` | 2 | `d42ed7b` | 638 | 3m45.6s | < 8.0 GB (0 swaps) | 0 |
| `TauTrack/Level73/Newform73.lean` | 2 | `d42ed7b` | 131 | 5.7s | 5.17 GB | 0 |
| `TauTrack/Level73/X0SeventyThree.lean` | 2 | `d42ed7b` | 384 | 6.2s | 5.29 GB | 0 |
| `TauTrack/Level73/Modularity73.lean` | 2 | `d42ed7b` | 278 | 10.8s | 6.30 GB | 0 |
| `TauTrack/Level73/Bridge73.lean` | 3 | `8e91d2e` | 930 | 10.1s | 6.15 GB | 0 |
| `TauTrack/Level73/Cert73.lean` | 3 / 4 | `8e91d2e`, `70af712` | 941 | 11.3s | 5.54 GB | 0 |
| `TauTrack/Level73/Instance73.lean` | 3 | `8e91d2e` | 779 | 8.5s | 6.10 GB | 0 |
| `TauTrack/Level73/BaseCert73.lean` | 4 | `70af712` | 505 | 9.2s | 5.58 GB | 0 |
| `TauTrack/Level73/BasePoint73.lean` | 4 | `70af712` | 951 | 8.9s | 6.21 GB | 0 |
| `TauTrack/Level73/System73.lean` | 4 | `70af712` | 138 | 6.9s | 5.95 GB | 0 |
| `TauTrack/Level73/Saturation73.lean` | 4 | `70af712` | 481 | 8.4s | 6.10 GB | 0 |
| `TauTrack/Level73/ShaTwo73.lean` | 5 | `a915fd5` | 348 | 9.0s | 6.12 GB | 0 |
| `TauTrack/HeegnerDenom/Packaging.lean` | 6 (stretch) | `7b8bdd0` | 225 | 7.6s | 5.92 GB | 0 |
| `TauTrack/Level73/StrongBSD73.lean` | 6 | `7b8bdd0` | 344 | 7.9s | 6.03 GB | 0 |
| **Total** | | | **8,350** (7,934 Lean) | | | **0** |

### 5. What was learned about `89b1` and `113a1`

Both remaining two-chart curves below 200 fit the exact template proved in T012 (`strongBSD_of_prime_level_denom`, `m = 2`, `r = 3`, `Δ = −N² < 0`, `c_N = #E(ℚ)_tors = 2`, `L/Ω = 1/2`, `T₀ ≠ O` of order 2, 2-curve isogeny class joined by a 2-isogeny), and `isGamma0Fn_etaUnit` + `etaUnit_mul_fricke` + `FrickeBezout.ofEtaUnitPoly` already handle their `d = 3` eta units verbatim:

* **`89b1 = [1, 1, 0, 4, 5]`** (`Δ = −89² = −7921`, `c₄ = −167`, `a₂ = 1 ≢ 3 (mod p)` for odd `p`, `tors = ℤ/2 = ⟨(−5/4, 5/8)⟩`, `c₈₉ = 2`, `deg φ = 5`, isogenous to `89b2 = [1, 1, 0, −1, 0]` with `Δ = 89`, `c₈₉ = 1`):
  * `(89 − 1)/12 = 22/3` (`n = 22`, `d = 3`), so `etaUnit 89 = (η(τ)/η(89τ))⁶` has divisor `22((0) − (∞))` and `t · (t ∘ w₈₉) = 89³`.
  * The 4 non-cuspidal poles in `φ⁻¹(O)` define a degree-4 polynomial `D(t) ∈ ℚ[t]` (already accepted directly by `ofEtaUnitPoly`).
  * Recommended CM field: `K = ℚ(√−2)` (`D = −8`, split at 89; minimal twist `[0, −1, 0, 223, −1855]`, conductor `5696`, rank 1, torsion `ℤ/2`). Alternatives: `D = −11` (cond `10769`, rank 1), `D = −67` (cond `399521`, rank 1).
* **`113a1 = [1, 1, 1, 3, −4]`** (`Δ = −113² = −12769`, `c₄ = −143`, `a₂ = −1 ≢ 3 (mod p)` for odd `p`, `tors = ℤ/2 = ⟨(3/4, −7/8)⟩`, `c₁₁₃ = 2`, `deg φ = 6`, isogenous to `113a2 = [1, 1, 1, −2, −2]` with `Δ = 113`, `c₁₁₃ = 1`):
  * `(113 − 1)/12 = 28/3` (`n = 28`, `d = 3`), so `etaUnit 113 = (η(τ)/η(113τ))⁶` has divisor `28((0) − (∞))` and `t · (t ∘ w₁₁₃) = 113³`.
  * The 5 non-cuspidal poles in `φ⁻¹(O)` define a degree-5 polynomial `D(t) ∈ ℚ[t]`.
  * Recommended CM field: `K = ℚ(√−7)` (`D = −7`, split at 113; minimal twist `[1, 0, 0, 146, 1749]`, conductor `5537`, rank 1, torsion `ℤ/2`) or `K = ℚ(√−2)` (`D = −8`; minimal twist `[0, −1, 0, 191, 2529]`, conductor `7232`, rank 1, torsion `ℤ/2`).
* **Scaling note**: because `deg(t_N) = 22` (at 89) and `28` (at 113) while `deg D = 4, 5`, the Sturm weights of `A = (4x − 3)D(t)²` and `C` will be larger than at 73, so splitting `ThetaN.lean` into smaller per-lattice files (to stay well below the 8G cap) and using the algebraic two-equation Bézout elimination of `BasePoint73.lean` (avoiding complex root bounds) will be the main engineering considerations.

### 6. Hygiene and scope check

* `git diff --name-status 1e286cd`: only added files in `tau-track/TauTrack/Level73/`, `tau-track/TauTrack/HeegnerDenom/{EtaUnitPoly,Check37bPoly,Packaging}.lean`, `scripts/numerics/level73_check.py`, and the moved task file `tasks/open/T012-strong-bsd-level-73.md` → `tasks/claimed/T012-strong-bsd-level-73.md`. Zero existing Lean files modified.
* `grep -rnE "\bsorry\b|\badmit\b|^axiom |native_decide"` across all 17 new Lean files: 0 matches.
* `scripts/numerics/level73_check.py` under 4G cap: exit 0 (`ALL T012 STAGE 0 EXACT CHECKS PASSED`).
