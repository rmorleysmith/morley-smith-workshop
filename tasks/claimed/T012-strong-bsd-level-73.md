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
