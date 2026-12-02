# CS-DO-MATCHING: `P` and `M` in Do's Euler-system setup over `ℚ(ζ₁₂)`

Construction sheet, 2 Dec 2026. Trajectory 1 of `S68-BB-WRAP-UP.md` §3.
Script: `scripts/numerics/zeta12_do_matching.py`. It asserts every number quoted here; the run takes
about 4 minutes.

Status tags follow `STRUCTURES.md`:
- *exact*: integer or exact identity in the script;
- *PARI*: conductor, root number and order at the centre from PARI's generalised Hecke characters
  (`gcharinit`/`gcharidentify`, PARI 2.19), with `lfuncheckfeq ≤ −124` in every case;
- *by hand*: an argument not checked against the paper.

## 0. Do's setup (from the scan of arXiv:2610.28196; conventions to recheck in the PDF)
- `K₀ = K₁K₂` is imaginary biquadratic. There are characters `ψ₁, ψ₁′` of `K₁` and `ψ₂` of `K₂`.
- The **conjugated side** is `χ⁻¹ = (ψ₁ψ₁′^c)~ ψ̃₂ N^t`.
- The **unconjugated side** is `ψ⁻¹ = (ψ₁ψ₁′)~ ψ̃₂ N^t`. Here `~` is pullback by the norm to `K₀`.
- Mackey gives `L(θ_{ψ₁′} ⊗ θ_{ψ₁} ⊗ θ_{ψ₂}, s) = L(χ, s) · L(ψ, s)`: a Garrett triple product
  splits into the two sides.
- **Self-duality** (Assumption 6.2(4)): `neb θ_{ψ₁′} = 1` and `neb θ_{ψ₁} · neb θ_{ψ₂} = 1`.
- **Sign.** The finite local signs of the triple must multiply to `+1`. Where the levels are not
  coprime, this is the condition that the scan recorded in place of the gcd condition.
- The rank-1 theorem gives `Sel_BK` of dimension 1 once a diagonal class is non-torsion.
  - Hypotheses: `p` splits completely in `K₀` (that is, `p ≡ 1 mod 12`), `p ∤ 6h`, `p ≥ 5`, and a
    conductor condition.
  - Theorems B and D need the weights `≥ 2`. The worked example (36.2.a.a, 189.3.d.b, 1568.1.c.a)
    nevertheless contains a weight-one form; recheck.

## 1. Our characters in Do's alphabet
- `ψ_E`: the character of `32a2` on `ℚ(i)` (primary generator).
- `Φ₁(α) = w^{e(α)} ᾱ` and `Φ₂(β) = w^{8 log₄ β} β²` (S69), where `w = e(1/24)`.
- `P = Φ₁∘N₁ · Φ₂∘N₂`, from S69 `PsiLSeries`.
- `M = ψ_E∘N₁ · ψ_ρ²∘N₂`, from S68.
- **`ν := Φ₁ / ψ̄_E` is a finite-order character of `ℚ(i)`.**
  - Its values are `ν(α) = w^{e(α) + 6k}`, where `iᵏα` is primary. They lie in `μ₈`.
  - `ν|_ℤ = χ₁₂`, and `ν ≠ ν^c`. *(exact)*
  - So `θ_ν` is a weight-one dihedral form with nebentypus `χ₋₄χ₁₂ = χ₋₃`, and
    `Φ₁ = ν · ψ̄_E`.

## 2. `M`: the unconjugated side of `(27a3, 27a3, 32a2)`
- Take `K₁ = ℚ(ω)`, `ψ₁ = ψ₁′ = ψ_ρ`, `K₂ = ℚ(i)` and `ψ₂ = ψ_E`, with weights `(2, 2, 2)`.
  - The unconjugated side `(ψ_ρψ_ρ)~ψ̃_E` is `M`.
  - The conjugated side `(ψ_ρψ̄_ρ)~ψ̃_E = N·ψ̃_E` has
    `L = L(32a2, s−1) · L(32a2 ⊗ χ₋₃, s−1)`. Both curves have analytic rank 0 (conductors 32 and
    288). *(PARI)*
- `M` has conductor `864²`, root number `−1` and order 1 at the centre. *(PARI)*
  - **This upgrades `M`'s functional equation from a named input (§4.1 of the wrap-up) to a PARI
    check.**
  - The Arb certificate `L′(M, 2) = 5.68566690522 ± 2·10⁻¹²` used exactly this conductor.
- **Signs.**
  - The weights are balanced, so `ε_∞ = −1 = ε(M) · (+1)(+1)`, and the finite signs multiply to
    `+1`.
  - By Prasad (1990), `ε₂ = +1` because `27a3` has good reduction at 2, and `ε₃ = +1` because `32a2`
    has good reduction at 3.
  - So `Σ = {∞}`: the cycle is the classical Gross–Kudla–Schoen cycle on modular curves, as in
    CS-GKS-TRIPLE C2.
- **What Do adds for `M`.** `M` is the *unconjugated* side. Per the scan, Do constructs that Euler
  system but applies only the conjugated one, and the Selmer group it controls is the
  anticyclotomic `Sel_{∅,0,0,∅}`, not Bloch–Kato's. A comparison is needed. *(by hand; recheck)*

## 3. `P`: four presentations as a conjugated side
Every presentation keeps `ψ₂ = Φ₂` (so `θ_{ψ₂} = f₂ = η(2z)³η(6z)³`, weight 3, nebentypus `χ₋₃`)
and `K₁ = ℚ(i)`. The choice is how to write `Φ₁ = ψ₁ · ψ₁′^c`.

The trace identities at all `p ≡ 1 (12)` below 700 are asserted (25 and 27 primes):
- `a_p(32a2) a_p(θ_ν) a_p(f₂) = tr_P + tr_Q`;
- `a_p(32a2) a_p(θ_{νψ̄_E²}) a_p(f₂) = p·tr_P + tr_{Q₃}`.

| Triple `(θ_{ψ₁′}, θ_{ψ₁}, f₂)` | Weights | `ε_∞` | Partner (unconjugated side) | `ε(partner)`, order | Finite signs |
|---|---|---|---|---|---|
| `(32a2, θ_ν, f₂)` | (2,1,3) | +1 | `Q = (νψ_E)~Φ̃₂`, cond `72²` | `+1`, 0 | **−1** |
| `(32a2⊗λ, θ_{νλ}, f₂)` | (2,1,3) | +1 | `Q_λ = Q·λ̃²`, cond `2¹²3⁴` | `−1`, 1 | +1 |
| `(32a2, θ_{νψ̄_E²}, f₂)` | (2,3,3) | −1 | `Q₃ = (νψ̄_E³)~Φ̃₂`, cond `72²` | `−1`, 1 | **−1** |
| **`(y² = x³ + 2x, θ_{νψ̄_E²λ}, f₂)`** | **(2,3,3)** | **−1** | `Q₃λ̃²`, cond `2¹²3⁴` | **`+1`, 0** | **+1** |

Notes on the table:
- `ε(P) = −1` with order 1 throughout. *(PARI, calibrated: conductor `144²`, as in S69 Lean.)*
- `λ` is a ring class character of `ℚ(i)` of conductor 8, of order 4: component `(1, 0)` of the ray
  class group `[4, 2]`. It is trivial on `ℤ`.
- **The twist `ψ₁′ ↦ ψ₁′λ`, `ψ₁ ↦ ψ₁λ` keeps `P` and both nebentypus conditions, and multiplies the
  partner by `λ²∘N₁`.**
- `θ_{ψ̄_Eλ}` has rational coefficients, and it is the curve `y² = x³ + 2x`. That curve has
  conductor 256 and rank 0, and is a quartic twist of `32a2`. *(PARI; scratch check, `aₚ` for
  `p < 400`)*
- Twists by ring class characters of odd conductor (5, 7, 9, 11, 13, 15) never change the partner's
  sign. Those of 2-power conductor (8, 16) always do. *(PARI, scratch search)*

### 3.1 The balanced triple `T_λ`
- **Definition.** `T_λ = (E₂₅₆ : y² = x³ + 2x, g₃ = θ_{νψ̄_E²λ}, f₂ = η(2z)³η(6z)³)`.
- **Weights** `(2, 3, 3)` are balanced, since `3 < 2 + 3`. So `ε_∞ = −1`.
- **Self-duality.** `neb E₂₅₆ = 1`, and `neb g₃ · neb f₂ = χ₋₃ · χ₋₃ = 1`. *(by hand: `λ|_ℤ = 1`,
  `ν|_ℤ = χ₁₂`)*
- **Local signs.**
  - `E₂₅₆` is unramified at 3, so by Prasad `ε₃ = +1`.
  - The finite product is `+1`, so `ε₂ = +1`.
  - Hence `Σ = {∞}`, and the coherent algebra is `M₂(ℚ)`.
- **`L(T_λ, s) = L(P, s − 1) · L(Q₃λ̃², s)`.** It vanishes to order exactly 1 at the centre, and all
  of that order is `P`'s:
  - `Λ(P, 2) = 0` in Lean;
  - `L′(P, 2) ≠ 0` is certified by Arb;
  - `L(Q₃λ̃², 3) ≠ 0` comes from PARI.
- **So `P` is the conjugated side of a balanced triple whose only vanishing is `P`'s.**
  - The sign sits at `∞` alone.
  - All weights are `≥ 2`, which removes the weight-one obstruction of the first presentation.
  - The finite local signs are `+1`.
  - This is the situation in which Do's diagonal classes (Darmon–Rotger, balanced region) live on
    Kuga–Sato varieties over modular curves: `W₀ × W₁ × W₁`, the generalized Gross–Kudla–Schoen
    cycle.

### 3.2 What this gives, and what it does not yet
- **If Do's remaining hypotheses hold for `T_λ`** (to check: §0 list, the conductor condition at 2,
  big image, and the Selmer local conditions):
  - a non-torsion diagonal class gives `dim Sel_BK(P) = 1`;
  - that is the upper-bound half of Beilinson–Bloch/Bloch–Kato for `P`.
- **Non-torsion** of that class is the open step.
  - Darmon–Rotger's `p`-adic Gross–Zagier formula expresses its `p`-adic Abel–Jacobi image as a
    Garrett–Rankin `p`-adic `L`-value outside the interpolation range.
  - Over `ℂ`, a height formula in weights `(2, 3, 3)` is conjectural: Gross–Kudla in higher weight;
    Yuan–Zhang–Zhang is parallel weight 2.
- **Two cycles for one motive.** `T_λ` gives a modular-curve cycle for `P`. `C₁₂`'s own
  Gross–Kudla–Schoen cycle (CS-GKS-TRIPLE) is another, on a non-Shimura curve. In rank 1,
  Beilinson–Bloch predicts their Abel–Jacobi images in `J(P)` are `ℚ`-proportional. This is a third
  route to the comparison of trajectory 3, after the generalized Heegner cycle of `(f₂, ℚ(i))`.
- **Caveat (review F3).** `L(P) = L(ψ)` is Weil's Jacobi-sum theorem, used here as a named input.
  Lean has `L(ψ) = L_RS`. The PARI identification checks `ψ` against PARI's character at 78 further
  prime ideals, numerically.

## 4. To check in the PDF (Do, arXiv:2610.28196)
1. The labelling `(ψ₁′, ψ₁, ψ₂)` and which side is `χ`, including the `N^t` shift for `(2,3,3)`.
2. The exact sign/conductor hypothesis of §6.2: is "finite local signs `+1`" enough when all three
   levels are even (`256`, level of `g₃`, `12`)?
3. Whether Theorems B and D, and the rank-1 Theorem 6.8.1, cover the weights `(2, 3, 3)` with
   `ψ₂ = Φ₂` of weight 3.
4. The Selmer local conditions (`{∅,0,∅,0}` against Bloch–Kato) on the conjugated side.
5. The big-image and non-Eisenstein conditions at a prime `p ≡ 1 (12)`, `p ≥ 13`.
