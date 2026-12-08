import Mathlib.Init

/-!
# Construction sheet for lane G (S79): Gross's formula, the analytic kernel, heights

Lane D's sheet for stages G0–G3 of `docs/S79-HEEGNER-PLAN.md`, written 8 Dec 2026 before and
during the build. It holds no declarations. Sources marked `[memory]` are quoted from memory.

## G0. Gross's formula at prime level (the definite twin)

**Statement** (Gross, *Heights and special values of L-series*, CMS Conf. Proc. 7 (1987),
Prop. 11.2 and §§ 1–4, `[memory]`). `N` prime, `B = B_{N,∞}`, left ideal classes `I₁, …, I_h` of
a maximal order with right orders `Rᵢ`, `wᵢ = |Rᵢ^×|/2`, `⟨eᵢ, eⱼ⟩ = wᵢδᵢⱼ`. For a fundamental
`D < 0` with `N` inert in `K = ℚ(√D)`, `u = |O_D^×|/2`, the Gross point is
`c_D = ½ Σᵢ hᵢ(D) eᵢ`, `hᵢ(D)` = embeddings `O_D → Rᵢ` modulo `Rᵢ^×`. For a newform `f` of
level `N` with `f`-component `c_f`:

`L(f, 1)·L(f ⊗ χ_D, 1) = (f, f)/(u²·√|D|)·⟨c_f, c_f⟩`, `(f, f) = 8π²∫_{Γ₀(N)\ℍ} |f|² dx dy`.

**Objects and how they interact, at 37** (`h = 3`, all `wᵢ = 1`, type number 2).
- The orders: `R₁`, `R₂` in `(−2, −37)` with explicit bases (`Orders37`); `2·nrd` is the form of
  S52's `gramA`, `gramC`; `R₃ ≅ R₂`.
- The Brandt matrices: `B(m)ᵢⱼ = r_{Iᵢ⁻¹Iⱼ}(2m)/2` from S52's four theta series (`Brandt37`):
  a Brandt system for all `m`, degree `σ₁⁽³⁷⁾(m)` by `θ_A + 2θ_B = −(1/12)(E₂ − 37E₂(37·))`,
  eigenvalues `a_m(37a1)` on `(0, 1, −1)` and `a_m(37b1)` on `(2, −1, −1)`.
- The Gross points: `hᵢ(D) = #{x ∈ Rᵢ : x² − Dx + (D² − D)/4 = 0}` (as `|Rᵢ^×| = |O_D^×| = 2`),
  counted by Gross's ternary forms `T = 4nrd − tr²` on `Rᵢ/ℤ` (`GrossPoints37`).
- The height-pairing form `Σ_m ⟨c_D, B(m)c_D⟩ qᵐ = (h(D)²/3)·E + (m_D²/6)·f_b`,
  `m_D = e₁ − e₂`: so `⟨c_f, c_f⟩ = 0` for `37a1` and `m_D²/6` for `37b1`.

**Objects at 11** (`h = 2`, `w = (2, 3)`; `GrossZagier/*11`): the orders `O₁ = ℤ⟨1, i, (1+j)/2,
(i+k)/2⟩` and `O₂ ∋ ω = (−2 − i + k)/4` of `(−1, −11)` (`Orders11`), the ideal lattice `I₁₂`,
theta series on `Γ₀(11)`, the relation `3θ₁ = 2θ₂ + θ₁₂`, `θ₁/4 + θ₁₂/6 = Eisenstein`,
`(θ₁ − θ₁₂)/4 = f₁₁`, Brandt matrices over `ℚ` equal to `CauchyDirichlet.brandt11` (`Brandt11`).
Gross points (`GrossPoints11`): ternary forms `S1`, `S2` (determinant `4·11²`), counts for
`|D| ≤ 120`, `c_D = (e₁u/4)e₁ + (e₂u/6)e₂` with height-pairing form
`(6/5)h²·E + (u²m_D²/20)·f₁₁`, `m_D = e₁ − e₂`; `m_D = 0` exactly at `D = −47, −103, −119`
among the 17 discriminants. `[script]` (`g0/gross11.py`):
`L(f₁₁, 1)L(f₁₁ ⊗ χ_D, 1)√|D|/m_D² = 0.185154362345596…` at the 14 others (the units cancel), and
the three twists with `m_D = 0` vanish.

**Shared machinery** (`Embeddings`): `nrd`, `ofCoord`, `embSet`, `root_iff` for any
`ℍ[ℚ, c₁, 0, c₃]`, and `ncard_embSet_eq` (embeddings ↔ ternary vectors), used at 37 and at 11.

**G0(b), the analytic half: what is missing, two routes.**
1. *Gross's proof (Rankin–Selberg).* Write `Rᵢ ⊇ φ(O_D) ⊕ φ(O_D)·j` with `j² ∈ ℚ`; summing over
   all embeddings turns `Σ_m ⟨c_D, B(m)c_D⟩qᵐ` into the trace to level `N` of `θ_K(τ)·E₁(Nτ)`,
   `E₁` the genus sum of the binary theta series (Siegel–Weil, weight 1, character `χ_D`). Then
   `(f, Tr(θ_K·E₁))` unfolds to `L(f ⊗ θ_K, 1) = L(f, 1)L(f ⊗ χ_D, 1)` times Gamma factors.
   Inputs: holomorphic weight-1 Eisenstein series with character (TauCeti's
   `EisensteinSeries/WeightOne` if present, else build), Petersson unfolding (lane B's
   `ShimuraKohnen/LiftUnfold`, `LiftAdjoint`), the Rankin–Selberg Dirichlet series (S69). This is
   G1's machinery at a definite quaternion algebra; plan it inside G1.
2. *D by D, exactly.* `L(f ⊗ χ_D, 1)·√|D| = Ω⁻·n_D` with `n_D` from twisted modular symbols
   (Birch–Manin, as `Manin/Level11Twist` at 11). Gross's formula for each `D` of the table is then
   the finite identity `n_D = κ·m_D²` with one constant `κ`. The level-37 modular symbols are
   needed for H1 anyway (`L(E^D, 1) ≠ 0` for 37a1); the 37b1 check rides on them.
   `[script]` (`g0/lval37f.py`): `L(f_b, 1)L(f_b ⊗ χ_D, 1)√|D|/m_D² = 1.2827215882649…` for all
   18 nonzero `m_D` with `|D| ≤ 120`, and the five `m_D = 0` twists vanish.
   *Done 8 Dec 2026* (`Gross37Twists`): for all 23 rows, `g(χ_D)·L(f_b, 1)·L(f_b ⊗ χ_D, 1) = κ·m_D²`
   with one `κ ≠ 0`, the five vanishings and the 18 nonvanishings as theorems; `EichlerCount37`:
   `e₁ + 2e₂ = 2·#Pic(O_D)` row by row.

## G1. The analytic kernel (refined in `docs/CS-GROSS-ZAGIER-G1.md`, 8 Dec 2026)

Holomorphic projection of `Tr(θ_K(τ)·∂_s E*(τ, s)|₀)` at level `N` (Gross–Zagier IV, `[memory]`):
for `(m, N) = 1` the coefficient is a main term `r_A(m)(α log m + β)`, a finite sum over
`0 < n < m|D|/N` of `σ′(n) r_A(m|D| − nN)`, and a regularised sum over `n ≥ 1` of
`σ(n) r_A(m|D| + nN) Q_{s−1}(1 + 2nN/(m|D|))` as `s → 1`; constants to be calibrated (G1.0 of the
docs sheet). This replaces the earlier note here (`r_A((m|D| − n²)/4N)`), written before the
derivation in the docs sheet. At `(37, −7)` the finite sum is empty for `m ≤ 7`. Inputs: TauCeti
`Complex.legendreQ`, upper incomplete gamma, `charE1MF`, general-level theta series; TauTrack
`RankinSelberg/`, `Zeros/` Eisenstein files, lane B's Poincaré unfolding read-only.

## G2. Heights (sheet items carried from `BSDLadder/BSD37LeadingCoeff`, pieces 1–2)

1. *`n = 1` for 37a1: `(0, 0)` generates `E(ℚ)`.*
   - An explicit bound `|ĥ − h| ≤ C`: Silverman (Math. Comp. 55 (1990)) gives, for the naive
     height `h(x)`, `−(1/8)h(j) − (1/12)h(Δ) − 0.973 ≤ ĥ − h/2 ≤ (1/12)h(j) + (1/12)h(Δ) + 1.07`
     in the `½`-normalization `[memory]`; for 37a1, `Δ = 37`, `j = 110592/37`. With TauCeti's
     normalization (no `½`) the constants double.
   - Then `n ≥ 2` forces a point `Q` with `ĥ(Q) ≤ ĥ((0, 0))/4 ≈ 0.0128`, hence `h(Q) ≤ 2C + 0.03`;
     search the finitely many such `x = a/d²` and check none is on `E`.
   - Cheaper partial step: for primes `q`, find `p` with `E(𝔽_p)` cyclic of order divisible by
     `q` and `(0, 0)` of order divisible by `q` there; then `q ∤ n`.
2. *`ĥ((0, 0)) = 0.0511114082…` as an enclosure.*
   - Local decomposition `ĥ = Σ_v λ_v` (Silverman, Math. Comp. 51 (1988) `[memory]`).
   - `λ_p` for good `p`: `max(0, log|x|_p)`-type, zero on integral points of non-singular
     reduction; `(0, 0)` is integral, so only `p = 37` (type `I₁`) and `∞` contribute after
     replacing `P` by a multiple in the identity component.
   - `λ_∞`: Tate's series in the Weierstrass `x` (converges when `x` is bounded away from the real
     roots; shift `x` first), or the `q`-series of the Néron function with `τ` from the period
     lattice (Szpiro's `RealPeriodPositive` and `EichlerShimura37` give the lattice).
   - Rigorous enclosure: interval arithmetic on finitely many terms plus a geometric tail.
3. *Local heights of Heegner points* (`⟨y_K, T_m y_K⟩`, the G2 proper): at `p` inert in `K`,
   intersection numbers of CM points through `B_{p,∞}`, i.e. the Gross points above with `N`
   replaced by `p`; at `∞`, Green functions `Q_{s−1}` at CM points.

## G3. The comparison

Both sides are weight-2 forms on `Γ₀(N)`; Sturm's bound (7 coefficients at 37) reduces the
equality to finitely many coefficients; projecting to `f` gives `L′(E/K, 1) = c·ĥ(y_K)`.

## Libraries listed, 8 Dec 2026

TauCeti: no `Brandt`, no optimal embedding, no `GrossPoint` (`grep -rl` on the tree); Waldspurger
only in comments. Mathlib (octo): nothing for Brandt matrices, optimal embeddings, Gross's formula
or ternary weight-3/2 theta series; `ℍ[R, c₁, c₂, c₃]` with `normSq` only for Hamilton's
quaternions. TauTrack: `CauchyDirichlet/Brandt` (tables, not derived), Newform389 Brandt files,
`S73/RotationAverage`. morley-smith-formal `origin/main`: `CauchyDirichlet/Brandt`, `OperatorBell`.
-/
