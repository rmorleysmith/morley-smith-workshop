# Construction sheet: `Ш(27a3)[3] = 0` by 3-isogeny descent

28 Nov 2026. Follows `Ш(27a3)[2] = 0` (`S56/Sha27Two.lean`, `docs/S56-PROGRESS.md`, ninth entry). Toward the BSD
input `#Ш = 1` of `birchSwinnertonDyer_27a3_of_sha`.

## Objects

- `E : y² + y = x³` (27a3), or the model `W : y² = x³ + 1/4` (S52's `curve27a3Model`). The point `T = (0, 0)` of `E`
  (`(0, ±1/2)` on `W`) has order 3; `E(ℚ) = ⟨T⟩ ≅ ℤ/3` (`card_torsion_curve27`, rank 0 from S52).
- `Φ = ⟨T⟩ ⊂ E(ℚ)` and Vélu's isogeny `φ = veluIsogeny E Φ : E → E' = E/Φ` (TauCeti
  `Isogeny/Velu/Isogeny.lean`: degree `#Φ = 3`, separable, kernel `Φ`, `E'` elliptic). The coefficients of `E'` are
  not computed there; which Cremona curve `E'` is has not been checked.
- `E[φ] = Φ ≅ ℤ/3` with trivial Galois action; `E'[φ̂] ≅ μ₃` (Weil pairing on kernels; TauCeti has
  `localTateKerWeilPairing`).
- `Sel_φ ⊆ H¹(ℚ, E[φ])`, `Sel_φ̂ ⊆ H¹(ℚ, E'[φ̂])` (TauCeti `GaloisCohomology/Selmer/Isogeny/Basic.lean`), with the
  descent sequences `0 → E'(ℚ)/φE(ℚ) → Sel_φ → Ш(E)[φ] → 0` and the same for `φ̂`; the order formula
  `#Sel_φ = [E'(ℚ) : φE(ℚ)]·#Ш(E)[φ]` (`TauCeti.Isogeny.card_selmerGroup`).

## Interactions

1. `Ш(E)[3] = 0` follows from `Ш(E)[φ] = 0` and `Ш(E')[φ̂] = 0`: `φ_*` maps `Ш(E)[3]` into `Ш(E')[φ̂]` with kernel
   `Ш(E)[φ]`. To check: TauCeti's map on `Ш` induced by `φ` (`shafarevichTateMap`, named in `Isogeny/Finite.lean`)
   and the identification of its kernel with `Ш(E)[φ]`.
2. So the target is two counts: `#Sel_φ = [E'(ℚ) : φE(ℚ)]` and `#Sel_φ̂ = [E(ℚ) : φ̂E'(ℚ)]`.
3. `Sel_φ̂` explicitly: `H¹(ℚ, μ₃) ≅ ℚ^×/ℚ^{×3}` (TauCeti `FieldTheory/GaloisCohomology/Kummer.lean`, `kummerIso`,
   natural for restriction to completions). Good reduction away from 3 and `3 ∤ p` make a Selmer class unramified at
   `p` (TauCeti `Selmer/Isogeny/Unramified.lean`); an unramified Kummer class at `p ≠ 3` has `v_p ≡ 0 (mod 3)`
   (to find or prove). That leaves `±3^a`, i.e. the classes of `1, 3, 9`; the local condition at `ℚ₃` decides.
4. `Sel_φ` explicitly: `H¹(ℚ, ℤ/3) = Hom(G_ℚ, ℤ/3)`, cubic characters unramified outside 3. Two routes:
   (a) the only cyclic cubic field unramified outside 3 is `ℚ(ζ₉)⁺` (a discriminant bound; to formalise);
   (b) avoid it with TauCeti's orthogonality bound (`Selmer/Isogeny/Comparison.lean`,
   `relIndex_selmerGroup_relaxedAt_mul_relIndex_strictAt_dual_le`) at `S = {3}`, which bounds `Sel_φ` by `Sel_φ̂`
   and the local index at 3.
5. Local orders: `#H¹_φ(ℚ_v)·#H¹_φ̂(ℚ_v) = #E(ℚ_v)[φ]·#E'(ℚ_v)[φ̂]·|3|_v^{−1}` at finite `v`, and the real-place factor
   from the periods (TauCeti `Selmer/Isogeny/Local.lean`). At `v = 3` the factor `|3|₃^{−1} = 3` is where the work is.

## What is missing

- `E'` as an explicit curve (Vélu's formulas for the quotient by `⟨T⟩`; to compute and check by script before
  Lean).
- The unramified Kummer classes at `p ≠ 3` (step 3).
- The local image at `ℚ₃` of one of the two Kummer maps (step 5); with the product formula, that determines both.
- Step 1's identification, if TauCeti does not state it.

## What to read

TauCeti: `GaloisCohomology/Selmer/Isogeny/{Basic,Finite,Local,Comparison,Unramified}.lean`,
`GaloisCohomology/Isogeny/{Descent,Torsion,KummerComparison,Sha}.lean`, `Isogeny/Velu/*.lean`,
`FieldTheory/GaloisCohomology/Kummer.lean`. Silverman, *The Arithmetic of Elliptic Curves*, X.4 (descent via
isogeny); Cassels, *Arithmetic on curves of genus 1. VIII* (1965).
