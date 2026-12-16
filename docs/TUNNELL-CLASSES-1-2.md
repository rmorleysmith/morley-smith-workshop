# Tunnell's classes `n ≡ 1 (mod 8)` and `n = 2n'`: the quaternionic route

Status, 14 December 2026. Companion files:

- `scripts/numerics/tunnell_classes_lib.py`, `tunnell_classes_orders.py`,
  `tunnell_classes_cycles.py` (exact arithmetic, asserting), `tunnell_classes_trace.py`
  (floating point, a sanity check);
- `tau-track/TauTrack/GrossZagier/TunnellClassesOrders.lean` (algebraic layer),
  `TunnellClassesCentral.lean` (central values from the trace identity),
  `TunnellClassesWitness.lean` (the trace identity at `n = 1`, `m = 1`; Sturm form; constants);
- `TunnellClassesTwoPart.lean`, `TunnellClassesReduced.lean` (the trace over the `2`-part; the
  hypotheses `TraceOddS`, `TraceOddU`);
- `TunnellClassesLocal.lean`, `TunnellClassesOddCoeff.lean`, `TunnellClassesOddTrace.lean`,
  `TunnellClassesGenus.lean` (the trace over the odd part: its coefficients are `32·`(F), in
  Lean; Section 8.1) and `scripts/numerics/tunnell_classes_interface.py` (formula (F) in the
  shape of the Lean definitions, against the embedding numbers; exact, asserting).

The corpus proves Tunnell's criterion for squarefree `n ≡ 3 (mod 8)` by Gross's method on the
orders `R₁ = ℤ[ω] + 4𝒪_H`, `R₂` of the Hamilton quaternions
(`TunnellQuaternions`, `GrossHeightTunnell*`, `TunnellWaldspurger`). This note records how the
same route runs for the two remaining classes of root number `+1`, where `2` is ramified in
`K = ℚ(√−n)`. Tunnell's theorem (1983) and Gross's local orders (1988) are the classical results;
they are used here as checks.

Each statement carries one of three labels: **Lean** (proved in the files above), **computed**
(asserted by an exact script on the stated range), **open** (stated, not proved).

## 0. Summary

| | `n ≡ 3 (mod 8)` (corpus) | `n ≡ 1 (mod 8)` | `n = 2n'`, `n' ≡ 1 (mod 4)` |
|---|---|---|---|
| `D = disc K` | `−n` | `−4n` | `−8n'` |
| `2` in `K` | inert | ramified, `K₂ = ℚ₂(i)` | ramified, `K₂ = ℚ₂(√−2n')` |
| order | `R₁ = ℤ[ω] + 4𝒪_H`, `R₂` | `S = ℤ[i] + 4𝒪_H` | `U = ℤ[i+j] + 4𝒪_H` |
| reduced discriminant | `32` | `32` | `32` |
| class number, units `u_i` | `2`; `(6, 2)` | `4`; `(4, 4, 4, 4)` | `2`; `(2, 2)` |
| type number | `2` | `1` | `1` |
| `f₃₂`-eigenspace | `e₁ − e₂`-line | plane `⟨e₀ − e_ab, e_a − e_b⟩` | line `e₀ − e₁` |
| counted objects | embeddings into `R₁`, `R₂` | embeddings into `S` by type `(ℤ/2)²` | embeddings into `U` by type `ℤ/2` |
| Tunnell's count | `(e₁ − e₂)/2` | `a(n) = (N₀₀ − N₁₁)/2` | `b(n') = (N₀ − N₁)/2` |
| identity | `√n·L·L = (π²/2)⟨f,f⟩ a(n)²` | `√n·L·L = (π²/2)⟨f,f⟩ a(n)²` | `√(2n')·L·L = π²⟨f,f⟩ b(n')²` |
| status of the identity | Lean, unconditional | Lean, unconditional (`tunnell_central_value_mod8_eq_1`, §11.4) | Lean, unconditional (`tunnell_central_value_even`, §11.4) |

Here `L·L = L(f₃₂, 1)·L(f₃₂ ⊗ χ_D, 1)`, `⟨f, f⟩` is the Petersson norm on `Γ₀(32)` in the
normalisation of the corpus, and `L(f₃₂ ⊗ χ_D, s) = L(E_n, s)` for the congruent number curve
`E_n : y² = x³ − n²x`. In both new classes the constant agrees with Tunnell's formulas
`L(E_n, 1) = a(n)²β/(4√n)` and `L(E_{2n'}, 1) = b(n')²β/(2√(2n'))`, `β = ∫₁^∞ dx/√(x³ − x)`.

The identity is again "Tunnell's count squared is proportional to `√n·L(E_n, 1)`". What changes
is the meaning of the count: for `2` inert it is a difference of embedding numbers into two
non-conjugate orders; for `2` ramified there is one order up to conjugacy, every right order
receives the same number of embeddings, and the count is a difference of embedding numbers of
one order by **local type at 2**.

## 1. Notation

`B = (−1, −1)_ℚ` is the Hamilton algebra, `𝒪_H` the Hurwitz order, `P = (1+i)𝒪_H` its prime
above `2`. `f₃₂ = η(4z)²η(8z)² = q − 2q⁵ − 3q⁹ + …` is the newform of level `32`, the form of
`E₁ : y² = x³ − x`; it has complex multiplication by `ℚ(i)` and `f₃₂ ⊗ χ₋₄ = f₃₂`.

Tunnell's counts (`TauTrack.Siegel.Tunnell.tunnellSeries`):

- `n` odd: `a(n) = coeff_n(η(8z)η(16z)θ(2z))`, `2a(n) = 2#{x² + 2y² + 32z² = n} − #{x² + 2y² + 8z² = n}`;
- `n = 2n'`, `n'` odd: `b(n') = coeff_{n'}(η(8z)η(16z)θ(4z))`,
  `2b(n') = 2#{x² + 4y² + 32z² = n'} − #{x² + 4y² + 8z² = n'}`.

For an order `O ⊂ B` with class set `Cl(O) = {[I_g]}` of left ideal classes, `u_g = #O_g^×` for
the right order `O_g` of `I_g`, the Brandt module is `ℚ[Cl(O)]` with `⟨e_g, e_h⟩ = w_g δ_gh`,
`w_g = u_g/2`, and Brandt operators `T_m`; `Σ_m ⟨e_g, T_m e_h⟩ q^m = ½θ_{I_h⁻¹I_g}`. For `K = ℚ(√−n)` with `𝒪_K = ℤ[√−n]` (so
`n ≡ 1, 2 (mod 4)`), `h = h(D)`, `u = #𝒪_K^×/2`, and an embedding `α ∈ O`, `α² = −n`, the
**Gross cycle** is

    c(α) = Σ_{[𝔞] ∈ Pic(𝒪_K)} e_{[O𝔞]} ∈ ℤ[Cl(O)].

`𝒪_K` is the maximal order of `K`, so every embedding of `ℤ[√−n]` into an order of `B` is
optimal; no conductor bookkeeping is needed in these two classes.

## 2. The orders

Gross's local orders in the division algebra `B₂` attached to a quadratic extension `K₂/ℚ₂` are
`𝒪_{K₂} + P^{c−1}`, of reduced discriminant `2^c`. Level `32` is `c = 5`, `P⁴ = 4𝒪_H`:

    S = ℤ[i] + 4𝒪_H     = ℤ⟨1, i, 2(j+k), 2(j−k)⟩ = ℤ[i] ⊕ (1+i)³ℤ[i]·j,
    U = ℤ[i+j] + 4𝒪_H   = ℤ⟨1, i+j, 2(i−j), 2k⟩   = ℤ[√−2] ⊕ 2ℤ[√−2]·k,

with `(i+j)² = −2`. For `n ≡ 1 (mod 8)`, `ℚ₂(√−n) = ℚ₂(i)` and `S` is the order of that field.
`U` contains `i+j` of norm `2` and `3i − j` of norm `10`, hence both `ℤ₂[√−2]` and `ℤ₂[√−10]`,
the two possibilities for `n' ≡ 1 (mod 4)`. The orders `R₁`, `R₂` of the corpus receive no
embedding of `ℤ[√−n]` for `n ≡ 1, 2 (mod 4)`: a trace-zero element `z + 4h` of `R₁`
(`z = x + yω`, `h ∈ 𝒪_H`) has `y ≡ 2x (mod 4)` and reduced norm `≡ x² − xy + y² ≡ 0` or
`3 (mod 4)`, and `R₂` is locally isomorphic to `R₁`.

**Lean** (`TunnellClassesOrders`, Section 1): `ordS`, `ordU` are `ℤ`-subalgebras of `B2`;
`mem_ordS_iff_gauss_add_four_hurwitz` and `mem_ordU_iff_adjoin_add_four_hurwitz` are the
equalities `S = ℤ[i] + 4𝒪_H`, `U = ℤ[i+j] + 4𝒪_H`.

Exact data (**computed**, `tunnell_classes_orders.py`; class sets by `3`-neighbours, checked
against the mass formula; type number by isometry of Gross's ternary lattices `{2x − tr x}`):

| order | definition | level | `H` | units `u_g` | mass | types | `f₃₂` mult. | `f₆₄` mult. |
|---|---|---|---|---|---|---|---|---|
| `R₁` | `ℤ[ω] + 4𝒪_H` | 32 | 2 | 6, 2 | 2/3 | 2 | 1 | – |
| `S` | `ℤ[i] + 4𝒪_H` | 32 | 4 | 4, 4, 4, 4 | 1 | 1 | 2 | – |
| `U` | `ℤ[i+j] + 4𝒪_H` | 32 | 2 | 2, 2 | 1 | 1 | 1 | – |
| `V₅` | `ℤ[i+2j] + 4𝒪_H` | 32 | 2 | 2, 2 | 1 | 1 | 0 | 0 |
| `S₁` | `ℤ[i] + 4(1+i)𝒪_H = ℤ⟨1, i, 4j, 4k⟩` | 64 | 6 | 4, 2, 2, 4, 4, 4 | 2 | >1 | 2 | 2 |
| `S₅` | `ℤ[i+2j] + 4(1+i)𝒪_H` | 64 | 4 | 2, 2, 2, 2 | 2 | 1 | 0 | 2 |

`V₅` is the level-32 order for `n ≡ 5 (mod 8)`; its Brandt module has no cuspidal part, in
agreement with root number `−1` in that class.

### Class sets and theta series

`Cl(S) = {0, a, b, ab} ≅ (ℤ/2)²`, with representatives `S`, `S(1+2j+2k) + 3S`,
`S(1+2j−2k) + 3S`, `S(1+i+2j+2k) + 5S`; `Cl(U) = {0, J} ≅ ℤ/2` with `J = U(i+j+2k) + 3U`.
All right orders are conjugate to `S`, resp. `U`, so the class set is a torsor under the group of
two-sided ideal classes; the normaliser of `S₂` modulo `ℚ₂^×S₂^×` has order `16` and the global
normaliser has image `⟨1+i, j⟩` of order `4`.

Normalised norm forms `2·nrd/nrd(I)`:

    G_0  = diag(2, 2, 16, 16),
    G_a  = G_b = [[6,−2],[−2,6]] ⊕ [[6,−2],[−2,6]],
    G_ab = [[4,0,2,2],[0,4,2,−2],[2,2,10,0],[2,−2,0,10]],
    G_U  = diag(2, 4, 8, 16),
    G_J  = [[4]] ⊕ [[6,4],[4,8]] ⊕ [[8]].

Brandt operators: for `S`, `T₃ = 2·[[0,1,1,0],[1,0,0,1],[1,0,0,1],[0,1,1,0]]`,
`T₅ = 2 + 4·(0 ab)(a b)`; for `U`, `T₅ = [[2,4],[4,2]]`. The Brandt module of `S` splits as

    ℚ[Cl(S)] = ℚ(1,1,1,1) ⊕ ℚ(1,−1,−1,1) ⊕ V_f,   V_f = ⟨e₀ − e_ab, e_a − e_b⟩,

with eigenvalues `σ(m)`, `χ₋₄(m)σ(m)` and `a_m(f₃₂)` for odd `m`. The multiplicity `2` of `f₃₂`
is the dimension of the space of `S₂^×`-invariants in the local representation at `2`
(`nrd(S₂^×) = 1 + 4ℤ₂`, which is where the twist `f ⊗ χ₋₄ = f` and the second Eisenstein line
come from).

**Lean** (`TunnellClassesOrders`, Sections 2–3): the ideals `idealSa`, `idealSab`, `idealUJ`
with `mem_idealSa_iff` etc. (`I = S·g + ℓS`) and closure under the order; `gramS`, `gramSa`,
`gramSab`, `gramU`, `gramUJ : Gram32` with `two_mul_nrd_*`; by the Sturm bound of `M₂(Γ₀(32))`

    formS32_eq : (θ_S − θ_ab)/4 = η(4z)²η(8z)²,     formU32_eq : (θ_U − θ_J)/2 = η(4z)²η(8z)²,

and the splittings of the height-pairing forms

    grossThetaS c = ½(Σc)²·eisS + ½(c₀ − c_a − c_b + c_ab)²·eisSTwist + ((c₀ − c_ab)² + (c_a − c_b)²)·f₃₂,
    grossThetaU c = ½(c₀ + c₁)²·eisU + ½(c₀ − c₁)²·f₃₂,

where `grossThetaS c = ½Σ_{g,h} c_g c_h θ_{g+h} = Σ_m ⟨c, T_m c⟩q^m`,
`eisS = (θ_S + 2θ_a + θ_ab)/4`, `eisSTwist = (θ_S − 2θ_a + θ_ab)/4`, `eisU = (θ_U + θ_J)/2`.

## 3. Embeddings and their types at 2

An embedding of `ℤ[√−n]` into `S` is a trace-zero element of norm `n`:

    α = x·i + 2p(j+k) + 2r(j−k),      x² + 8p² + 8r² = n.

Its **type** is `(p mod 2, r mod 2) ∈ (ℤ/2)²`; `N_{st}(n)` is the number of embeddings of type
`(s, t)`. For `U` and `n = 2n'`:

    α = y(i+j) + 2b(i−j) + 2c·k,      y² + 4b² + 2c² = n';

for `n' ≡ 1 (mod 4)` the coordinate `c` is even, the type is `c/2 mod 2`, and `N₀`, `N₁` count
the two types.

**Proposition 3.1 (Lean).** For `n ≡ 1 (mod 8)`:
`#Emb(ℤ[√−n], S) = #{x² + 2y² + 8z² = n}` (`ncard_embS_eq_tunnell8`), `N₁₀ = N₀₁`, and

    2a(n) = N₀₀(n) − N₁₁(n)                (two_mul_coeff_tunnellSeries_one_eq_embS).

For `n' ≡ 1 (mod 4)`: `#Emb(ℤ[√−2n'], U) = #{x² + 4y² + 8z² = n'}`
(`ncard_embU_eq_tunnell8`) and

    2b(n') = N₀(2n') − N₁(2n')              (two_mul_coeff_tunnellSeries_two_eq_embU).

*Proof.* `x² + 2y² + 8z² = n ≡ 1 (mod 8)` forces `y` even, `y = 2p`, and the form becomes
`x² + 8p² + 8z²` with `(p, z)` the coordinates on `2(j+k)`, `2(j−k)`. The form
`x² + 2y² + 32z²` is the sublattice `z` even, so
`2#{32} − #{8} = N₀₀ + N₁₀ − N₀₁ − N₁₁`, and conjugation by `j` exchanges `p` and `r`. The
even case is the same with `x² + 4y² + 8z²`, `z = c/2`. ∎

**Proposition 3.2 (computed, `n ≤ 520`).** For squarefree `n ≡ 1 (mod 8)`, `n > 1`:
`N₀₀ + N₁₁ = N₀₁ + N₁₀`. Equivalently `#{x² + 16a² + 16b² = n} = ½#{x² + 8p² + 8r² = n}`. This
is the vanishing of the pairing of the Gross cycle with the character `(1, −1, −1, 1)` of `Cl(S)`,
a genus character of `K`; it fails at `n = 1`, where the class group is trivial. A proof is
expected from a weight-3/2 identity whose difference is a unary theta series; it is not needed
for the central value (Section 5).

Local structure at `2`. For `2` inert, `R₁ ⊗ ℤ₂ = 𝒪_{K₂} + P⁴` is not a direct sum of
`𝒪_{K₂}`-modules along `j`. For `2` ramified,

    S₂ = 𝒪_{K₂} ⊕ 𝔭³·j,        U₂ = 𝒪_{K₂} ⊕ 𝔭²·k        (𝔭 the prime of K₂),

a direct sum with no congruence linking the two coordinates. At odd `p | n` Gross's congruence
`a ≡ εb` between the two coordinates of `S_p = 𝒪_{K_p} + 𝒪_{K_p}j` is unchanged.

## 4. Gross cycles

**Statement (C_S) (computed, squarefree `n ≡ 1 (mod 8)`, `n ≤ 520`).** There is a bijection
`φ : Cl(S) → (ℤ/2)²`, `φ(0) = (0,0)`, `φ(a) = (0,1)`, `φ(b) = (1,0)`, `φ(ab) = (1,1)`, independent
of `n`, such that for every embedding `α` of type `t`

    c(α)_g = u·N_{t+φ(g)}(n)/4.

In particular `c(α)` depends only on the type of `α`, `c(α) = c(−α)`, the four types give the
four translates of one cycle under `Cl(S)`, and

    ‖proj_{V_f} c(α)‖² = u²·a(n)²/4.

**Statement (C_U) (computed, squarefree `n' ≡ 1 (mod 4)`, `2n' ≤ 520`).**
`c(α)_g = N_{t+g}(2n')/2` and `‖proj_f c(α)‖² = b(n')²/2`. For `n' ≡ 3 (mod 4)` (root number
`−1`) the cycle has `c₀ = c₁` and projection `0`.

The factor `4/u = 2·[S^× : 𝒪_K^×]` (resp. `2 = 2·[U^× : 𝒪_K^×]`) is the number of embeddings
above one point of the cycle: the conjugates under the unit group and the two orientations `±α`.
Summing over `g`, `N₀₀ + N₀₁ + N₁₀ + N₁₁ = 4h/u` and `N₀ + N₁ = 2h`. A proof of (C_S), (C_U) from the decomposition `S₂ = 𝒪_{K₂} ⊕ 𝔭³j` is
sketched as follows and is **open** as a written proof: the class of `S𝔞` is determined by the
local classes at the primes of `S`'s level and at `2`; the type of `α` is the class of the pair
(embedding, orientation) under `S₂^×`-conjugacy refined by the normaliser, and multiplication by
`𝔞` moves it through the image of `Pic(𝒪_K)` in the two-sided class group.

Because the type number is `1`, the sum over all embeddings
`Σ_g (#Emb into O_g)/(2w_g)·e_g` is a multiple of `(1,1,1,1)` and pairs to zero with `f₃₂`; the
cycle of a single `Pic(𝒪_K)`-orbit is the object that carries the information. In the inert case
the two descriptions agree because the two right orders are not conjugate.

## 5. The central value

### 5.1 What the corpus already gives for `2 | D`

`petersson_trace_eq_central_L_product` (`RankinSelbergOne`) has no coprimality hypothesis between
the level and `D`: for every fundamental `D < 0` and the eigenform `f = f₃₂`,

    ⟨f, tr^{32|D|}_{32}(Θ_K·E₁^{(32,D)})⟩ = (32/(8π²))·√|D|·L(f, 1)·L(f ⊗ χ_D, 1),

with `Θ_K = h/(2u) + Σ r_K(m)q^m` and `E₁^{(32,D)} = Σ_{t | 32} μ(t)χ_D(t)(32/t)Θ_K((32/t)z)`.
For `2 | D`, `χ_D(2) = 0` and `E₁^{(32,D)} = 32·Θ_K(32z)`: no Möbius correction and no oldform
term (in the inert case `traceMF_thetaKE1Prod_eq_32` produces a term in `M₂(Γ₀(16))`).
Coprimality enters the corpus only in the evaluation of the trace (`GrossTraceLocal`,
`GrossTraceAllD`).

### 5.2 The trace identity

**Statement (T_S) (open; floating-point check).** For squarefree `n ≡ 1 (mod 8)`, `D = −4n`,

    tr^{32|D|}_{32}(Θ_K·E₁^{(32,D)}) = grossThetaS(N₀₀, N₀₁, N₁₀, N₁₁) = ½ Σ_{g,h} N_g N_h θ_{g+h}.

**Statement (T_U) (open; floating-point check).** For squarefree `n' ≡ 1 (mod 4)`, `D = −8n'`,

    tr^{32|D|}_{32}(Θ_K·E₁^{(32,D)}) = 4·grossThetaU(N₀, N₁) = 2(N₀² + N₁²)θ_U + 4N₀N₁θ_J.

Equivalently, with the cycle `c_D` of Section 4, both read
`tr = 16·Σ_m ⟨c_D/u, T_m(c_D/u)⟩ q^m`.

Evidence:

- `n = 1`: `tr = 32·Θ_K(z)Θ_K(8z) = 2θ_S` and `N = (2, 0, 0, 0)`; `n' = 1`:
  `tr = 32·Θ_K(z)Θ_K(4z) = 8θ_U` and `N = (2, 0)`. These two cases are exact (four, resp. eight,
  cosets) and are being formalised separately (`TauTrack/CentralValue32/`, branch `deep/norm32`).
- `tunnell_classes_trace.py` evaluates the trace as a sum over the `ψ(32|D|)/48` cosets at two
  points of the upper half plane, for `n ∈ {1, 17, 33, 41, 57, 65}` and
  `n' ∈ {1, 5, 13, 17, 21, 29}`: the two sides agree to relative error `< 10⁻¹¹`. This tests the
  whole form, Eisenstein part included.
- The `f₃₂`-component of the identity is equivalent to Tunnell's formula; mpmath confirms the
  formulas for the 154 squarefree `n ≡ 1, 2, 3 (mod 8)` up to `520` to `5·10⁻¹⁷`.

By the Sturm bound, each of (T_S), (T_U) is the equality of the nine coefficients `q⁰, …, q⁸`.

Since Section 8.1 the left sides are known in Lean: the `m`-th coefficient of the trace is
`32·`(F) (`qExpansion_traceOddS_coeff`, `qExpansion_traceOddU_coeff`, all `m`). So (T_S), (T_U)
are equivalent, in Lean, to the nine arithmetic identities `GenusCountS n`, `GenusCountU n'` of
Section 8.2 (`traceOddS_iff_genusCountS`, `traceOddU_iff_genusCountU`), and these are computed
exactly for all squarefree `n`, `n' ≤ 520` (`tunnell_classes_interface.py`).

### 5.3 The central value from the trace identity (Lean)

`TunnellClassesCentral.lean` proves, with (T_U) resp. (T_S) as the single hypothesis
(`TraceHeightU`, `TraceHeightS`):

    √(2n')·L(f₃₂, 1)·L(f₃₂ ⊗ χ_{−8n'}, 1) = π²·⟨f₃₂, f₃₂⟩·b(n')²       (n' ≡ 1 mod 4),
    √n·L(f₃₂, 1)·L(f₃₂ ⊗ χ_{−4n}, 1)    = (π²/2)·⟨f₃₂, f₃₂⟩·a(n)²     (n ≡ 1 mod 8).

The hypothesis is an identity between two explicit modular forms of weight `2` on `Γ₀(32)`; it
names neither an `L`-value nor Tunnell's count. The proof is Rankin–Selberg (5.1), the splitting
of `grossTheta*` (Section 2), Proposition 3.1, and the orthogonality of `f₃₂` to the Eisenstein
combinations. The derivation of the constants:

    (32/(8π²))·√(8n')·L·L = 4·((N₀ − N₁)²/2)·⟨f,f⟩ = 8b²⟨f,f⟩,
    (32/(8π²))·√(4n)·L·L  = ((N₀₀ − N₁₁)² + (N₀₁ − N₁₀)²)·⟨f,f⟩ = 4a²⟨f,f⟩.

The second line does not use Proposition 3.2: the coefficient of `eisSTwist` is multiplied by
`⟨f₃₂, eisSTwist⟩ = 0`.

In terms of cycles the identity is Gross's formula with an extra factor `1/2`:

    L(f, 1)·L(f ⊗ χ_D, 1) = (f, f)/(2u²√|D|)·‖proj_f c_D‖²,     (f, f) = 8π²⟨f, f⟩,

against `(f, f)/(u²√|D|)·‖proj_f c_D‖²` for `D` prime to the level. The factor is the local
factor at the prime dividing both the level and `D` in the formulas of Cai–Shu–Tian type
(recalled, not re-derived here); in the present route it is the outcome of (T_S), (T_U), where it
appears as `16 = 32/2`.

### 5.4 The genus-sum formula

**Statement (F) (computed: `S` for all squarefree `n ≡ 1 (mod 8)`, `U` for all squarefree even
`n`, `n ≤ 520`, `m = 0, …, 8`).** With `N' = 32/|D|₂` (`8` for `S`, `4` for `U`),
`n₀ = |D|/|D|₂`, `c₀ = h/(2u)`,

    ½⟨c_D, T_m c_D⟩/u² = c₀·(r_K(m) + [N' | m]·r_K(m/N'))
        + Σ_{k₁ + N'k₂ = n₀m, k₁, k₂ ≥ 1}  Σ_{D = D₁D₂, D₁ a product of odd prime discriminants dividing k₁}
              χ_{D₁}(−N')·r_{D₁,D₂}(k₁)·r_{D₁,D₂}(k₂),

`r_{D₁,D₂}(k) = Σ_{d | k} χ_{D₁}(d)χ_{D₂}(k/d)`, and constant term `c₀²` at `m = 0`. Since `m ≤ 8`
is the Sturm range, (F) holds for all `m` once its right side is known to be the `q`-expansion of
a form in `M₂(Γ₀(32))`; conversely (T) is the statement that `32·`(F) is the `q`-expansion of the
trace.

Compared with the corpus formula `grossTraceRHS` for `D` prime to `32`:

- the interior runs over `k₁ + N'k₂ = n₀m` instead of `k₁ + 32k₂ = |D|m`: the `2`-part of the
  level has been split between `D` and `N'`;
- the genus characters are indexed by the odd prime discriminants only (`2^{ω(n₀)}` subsets
  instead of `2^{ω(D)}`): the terms with `D₁` divisible by the prime discriminant at `2` carry
  `χ_{D₁}(−N') = 0`;
- the boundary term is `c₀(r_K(m) + [N' | m]·r_K(m/N'))`, against
  `2c₀(r_K(m) + [32 | m]·r_K(m/32))` in `grossTraceRHS`, while the interior keeps its weight:
  after the substitution `k₁ ↦ |D|₂k₁` it is the sum that the definition `grossTraceInterior 32`
  gives when read at `2 | D`. So `32·`(F) is not `16·grossTraceRHS`; the boundary alone is
  halved. This is the form the factor `1/2` of Section 5.3 takes on the level of coefficients.

**The interface, in the shape of the Lean definitions (Lean for the trace side; computed against
the embedding numbers).** Write `D = D₂·D_o` with `D₂ ∈ {−4, −8}` the part at `2` and `D_o > 0`
the odd part (`D_o = n` for `S`, `D_o = n'` for `U`; `D_o = 1` allowed), `ψ = χ_{D₂}`, `N' = 8`,
resp. `4`. For a set `S` of prime discriminants of `D_o` put `D₁ = ∏S`, `D₂' = D_o/D₁`. Then

    rGenusTw(D₁, D₂', ψ; k)   = Σ_{d | k} χ_{D₁}(d)·χ_{D₂'}(k/d)·ψ(k/d),
    genusTermTw(N'; k₁, k₂)   = Σ_{S, p_P | k₁ for all P ∈ S} χ_{D₁}(−N')·rGenusTw(k₁)·rGenusTw(k₂),
    genusInteriorTw(N'; M)    = Σ_{1 ≤ k₁ < M, N' | M − k₁} genusTermTw(N'; k₁, (M − k₁)/N'),
    oddTraceRHS(m)            = c₀²                                                   (m = 0),
                              = c₀·r_K(m) + [N' | m]·c₀·r_K(m/N') + genusInteriorTw(N'; m·D_o)  (m ≥ 1),

with `c₀ = −B_{1,χ_D}/2` (`thetaKConstTerm`; it equals `h/(2u)` by Dirichlet's class number
formula, `GrossGenus.classNumber_div_card_units_eq_rK_zero`) and `r_K(m) = Σ_{d | m} χ_D(d)`.
The two instances are

    genusSumS n m  = oddTraceRHS with (N', D, D_o, ψ) = (8, −4n, n, χ₋₄),
    genusSumU n' m = oddTraceRHS with (N', D, D_o, ψ) = (4, −8n', n', χ₋₈),

(`TunnellClassesLocal.lean`, `TunnellClassesOddTrace.lean`, `TunnellClassesGenus.lean`; `χ₋₄`,
`χ₋₈` are the explicit `chi4Int`, `chi8Int` of `CentralValue32`). Since
`χ_{D₂'}·ψ = χ_{D/D₁}`, this is (F) with the sum restricted to the `D₁` prime to `2`.
`tunnell_classes_interface.py` asserts, for the 50 squarefree `n ≡ 1 (mod 8)` and the 105
squarefree `n' ≡ 1 (mod 4)` up to `520` and `m = 0, …, 24`: `sturmS(N; m) = 32·genusSumS(n, m)`,
`sturmU(N; m) = 32·genusSumU(n', m)` (representation numbers beyond `m = 8` from the Gram
matrices), the agreement with (F) as implemented in `tunnell_classes_cycles.py`, the value of
`c₀`, and `4(6F(1) − F(5)) = (N₀₀ − N₁₁)² + (N₀₁ − N₁₀)² = 4a(n)²`, resp. `= 2(N₀ − N₂)² = 8b(n')²`.

### 5.5 Witnesses, Sturm form, constants (Lean)

`TunnellClassesWitness.lean`, on top of `CentralValue32/ThetaTrace` (the trace when every prime
of the level divides `D`), `PeterssonNorm`, `TwistEight`:

- `traceHeightS_one`, `traceHeightU_one`: the hypotheses hold at `n = 1` and `m = 1`. The traces
  are `32Θ(z)Θ(8z) = 2θ_S` and `32Θ(z)Θ(4z) = 8θ_U` (Sturm bound), and the embedding numbers by
  type are `(2, 0, 0, 0)` and `(2, 0)`.
- `traceHeightS_iff_coeff`, `traceHeightU_iff_coeff`: each hypothesis is equivalent to nine
  identities of complex numbers, `coeff_m(tr) = sturmS(N₀₀, N₀₁, N₁₀, N₁₁; m)`, `m < 9`, with

      sturmS(c; m) = ½(Σc_g²)·r_S(m) + (c₀ + c_ab)(c_a + c_b)·r_a(m) + (c₀c_ab + c_ac_b)·r_ab(m),
      sturmU(c; m) = 2(c₀² + c₁²)·r_U(m) + 4c₀c₁·r_J(m),

  `r_•(m)` the representation numbers of the class lattices (`shellsS`, …). For instance
  `sturmS(c; 1) = 2Σc_g²` and `sturmS(c; 5) = 4Σc_g² + 16(c₀c_ab + c_ac_b)`, so
  `6·sturmS(c; 1) − sturmS(c; 5) = 8((c₀ − c_ab)² + (c_a − c_b)²)`: the `f₃₂`-component of a
  form `G ∈ M₂(Γ₀(32))` is `(6g₁ − g₅)/8`, and only the coefficients of `q` and `q⁵` of the
  trace carry the central value.
- With `L(f₃₂, 1) = ϖ/4` and `⟨f₃₂, f₃₂⟩ = ϖ²/(8π²)`:
  `tunnell_central_value_mod8_eq_1_of_traceHeight : L(f₃₂ ⊗ χ_{−4n}, 1) = a(n)²ϖ/(4√n)`,
  `tunnell_central_value_even_of_traceHeight : L(f₃₂ ⊗ χ_{−8m}, 1) = b(m)²ϖ/(2√(2m))`, from the
  trace identities; and unconditionally `L(f₃₂ ⊗ χ₋₄, 1) = ϖ/4`, `L(f₃₂ ⊗ χ₋₈, 1) = ϖ/(2√2)`
  as the cases `n = 1`, `m = 1` (`a(1) = b(1) = 1` from the embeddings), in agreement with
  `CentralValue32`.

## 6. Where the route differs from the inert case

1. **Orders.** `ℤ[ω] + 4𝒪_H` is replaced by `𝒪_{K₂} + 4𝒪_H` for the ramified `K₂`; the reduced
   discriminant stays `32`. One order serves all `n` in a class because `K₂` takes one value
   (`ℚ₂(i)`) for `n ≡ 1 (mod 8)` and `U` contains both `ℤ₂[√−2]` and `ℤ₂[√−10]`.
2. **Type number.** It is `1` instead of `2`. The quantity `e₁(n) − e₂(n)` of the inert case has
   no analogue; it is replaced by `N₀₀ − N₁₁`, resp. `N₀ − N₁`.
3. **Local embedding data at 2.** The embeddings of `𝒪_{K₂}` into `S₂` fall into classes under
   `S₂^×`; the class group acts on them through the normaliser, and the type `(p, r) mod 2` is
   the invariant that the Gross cycle sees. For `2` inert the corresponding local count is `1`
   per order and the two orders `R₁`, `R₂` separate the classes.
4. **The two-sided ideal above 2.** The class set is a torsor under the two-sided class group
   (`(ℤ/2)²` for `S`, `ℤ/2` for `U`), generated by normalising elements at `2`; translation by
   it permutes the types by `φ`. The eigenvector of `f₃₂` is anti-invariant under the element
   `ab` (resp. `J`).
5. **Multiplicity.** `f₃₂` occurs twice in `ℚ[Cl(S)]`; the cycle of type `(0,0)` or `(1,1)` lies
   on the line `e₀ − e_ab` up to Eisenstein parts, the cycles of the mixed types on `e_a − e_b`.
6. **Genus theory.** The sum in (F) runs over the `2^{ω(n₀)}` subsets of the odd prime
   discriminants of `D`; the prime discriminant at `2` (`−4`, `8` or `−8`) never enters `D₁`.
   For `S` the genus character at `2` appears instead as the character `(1, −1, −1, 1)` of
   `Cl(S)`, through `eisSTwist` and Proposition 3.2.
7. **The constant.** The factor `1/2` of Section 5.3.
8. **Analytic side.** `E₁^{(32,D)}` is a single term and there is no oldform correction; the
   trace over the `2`-part of `Γ₀(32|D|)\Γ₀(32n₀)` has to be done directly (the Weil
   representation argument of `GrossTraceLocal` needs the level prime to the modulus).

## 7. Level 64

For `n' ≡ 1 (mod 4)` the orders `S₁ = ℤ[i] + 4(1+i)𝒪_H` (`n' ≡ 1 mod 8`) and
`S₅ = ℤ[i+2j] + 4(1+i)𝒪_H` (`n' ≡ 5 mod 8`) of reduced discriminant `64` carry the newform
`f₆₄ = f₃₂ ⊗ χ₈` (the form of `E₂`) with multiplicity `2`, and the Gross cycle over
`ℚ(√−n')` satisfies (**computed**, `n' < 520`)

    ‖proj_{f₆₄} c(α)‖² = u²·b(n')²/4.

This is a second route to the even class: the product is `L(f₆₄, 1)·L(f₆₄ ⊗ χ_{−4n'}, 1)` and
`f₆₄ ⊗ χ_{−4n'} = f₃₂ ⊗ χ_{−8n'}`, the form of `E_{2n'}`. It needs the level-64 analogue of every step and `⟨f₆₄, f₆₄⟩_{Γ₀(64)} =
2⟨f₃₂, f₃₂⟩_{Γ₀(32)}` (Rankin's residue; paper argument, not formalised). The level-32 route
through `U` is shorter and is the one recommended. The route "`f₆₄` over `ℚ(√−2n)` for odd `n`"
was not examined.

## 8. Lean: what is formalised and what remains

Formalised (no `sorry`, no `axiom`, no `native_decide`; `decide +kernel` for shell counts):

- `TunnellClassesOrders.lean`: Sections 2–3 above (orders, ideals, Gram matrices, theta
  identities, splittings, Proposition 3.1).
- `TunnellClassesCentral.lean`: `eisU_eq`, `eisS_eq`
  (`eisU = eisS = −E^{(2)}/48 + E^{(16)}/48 − E^{(32)}/24` in terms of `correctedE2AtLevel 32`);
  `heckeTNat_three_eisSTwist` (`T₃ eisSTwist = −4·eisSTwist`: the form `T₃g + 4g` has trivial
  nebentypus, so it lies in `M₂(Γ₀(32))`, and its first nine coefficients vanish; this uses the
  shells `r(6m)`, `m < 9`, of the three Gram matrices); `T_p f₃₂ = a_p f₃₂` for odd `p`;
  orthogonality of `f₃₂` to `eisU`, `eisS` (eigenvalues `−2 ≠ 6` at `5`) and to `eisSTwist`
  (eigenvalues `0 ≠ −4` at `3`); and the two central value identities of Section 5.3,
  `tunnell_waldspurger_even_of_traceHeight` and `tunnell_waldspurger_mod8_eq_1_of_traceHeight`,
  from `TraceHeightU`, `TraceHeightS`. `#print axioms` gives `propext`, `Classical.choice`,
  `Quot.sound`.

Corpus lemmas that apply unchanged:

- `petersson_trace_eq_central_L_product`, `twistChiD`, `thetaKE1Prod`, `traceMF`
  (`RankinSelbergOne`);
- `Gram32`, `thetaForm`, `coeff32_thetaForm`, `representationNumber_eq_shellCount`,
  `modForm32_eq_zero_of_coeff`, `eta32FormGamma0`, `qExpansion_eta32FormGamma0_coeff`
  (`TunnellQuaternions`);
- `embSet`, `root_iff` (`Embeddings`), `hurwitz`, `ofCoord_hurB` (`S73/HurwitzClassOne`);
- `two_mul_coeff_tunnellSeries` (`Siegel/TunnellSeries`), already stated for both theta factors;
- `peterssonInnerCosetsMF_Gamma0_eq_zero_of_hecke_ne`, `heckeTNat_correctedE2AtLevel`
  (`RankinSelbergOne`, `GrossProjections`);
- `rGenus`, `rK`, `thetaKConstTerm` (`GrossGenus`, `GrossTraceLocal`) for the statement of (F).

Corpus lemmas specific to `2` inert, to be replaced:

- `coprime_32_of_mod8_eq_3`, `chiD_32_eq_neg_one_of_mod8_eq_3`,
  `qExpansion_traceMF_thetaKProd_coeff … hcop hχ`, `traceMF_thetaKE1Prod_eq_32`
  (`TunnellWaldspurger`, `GrossTraceAllD`): replaced by a direct trace over the `2`-part,
  `tr^{32|D|}_{32n₀}(Θ_K(z)·32Θ_K(32z)) = 32·Θ_K(z)Θ_K(N'z)`, followed by the existing local
  trace sums at the odd primes of `D` with level `N'·`(2-part) prime to them;
- `conjN`, `localTraceSum`, `localTraceSum_mul` (`GrossTraceLocal`): they factor the trace over
  the prime powers of `|D|` under `Nat.Coprime N q`; the factor at `2` has to be supplied
  separately;
- `coeff32_grossTheta32_eq_grossTraceRHS`, `grossTraceRHS`
  (`GrossHeightTunnell`, `GrossTraceLocal`): the Brandt side for `R₁`, `R₂`; the replacement is
  "coefficient `m` of `grossThetaS(N)` equals `32·`(F)", a count of pairs of embeddings by type;
- `GrossHeightTunnellOrders`, `GrossHeightTunnellClK`, `GrossHeightTunnellFiber`: the fibre
  counts over `Cl(K)` use the two orders with unit groups of order `12` and `4`; for `S`, `U`
  the fibres are indexed by types and all unit groups are equal, which shortens the count.

What a discharge of `TraceHeightS`, `TraceHeightU` for general `n` requires, with the size of
the corresponding inert-case development as a guide:

- the coefficient side: the corpus analogue `coeff32_grossTheta32_eq_grossTraceRHS` rests on
  `GrossHeightTunnellOrders`, `…ClK`, `…Fiber`, `GrossHeightTunnell` (about 12 000 lines). For
  `S`, `U` the coefficient of `q^m` in `grossThetaS(N)` counts pairs `(α, b)`, `α` an embedding
  and `b` an element of reduced norm `m` (suitably normalised) of the ideal joining the two
  classes; writing `b = b₁ + b₂j` in `K ⊕ Kj`, the pairs with `b₂ = 0` give the boundary term of
  (F) and the others the genus sum. This count has not been formalised for `S`, `U`; formula (F)
  is checked by `tunnell_classes_cycles.py` for `m ≤ 8`.
- the trace side: `GrossTraceLocal`, `GrossTraceAllD` (about 4 600 lines) assume the level prime
  to the modulus of the character. The `2`-part is the following local computation, which
  extends `CentralValue32.sum_localF_lowerUnip`: with `q = |D| = q₂n₀`, `γ_c = [1, 0; n₀c, 1]`,
  `c mod q₂`, and `Θ_K ∣ γ` expanded by `thetaKCoeff` (`localF q χ A r k = Σ_j W₀((r, j)·A)·e(kj/q)`,
  `W₀(v) = χ(v₂)[v₁ = 0]`), the condition `r + jn₀c ≡ 0 (mod q)` for a unit `j` has exactly one
  solution `c mod q₂` when `n₀ | r` and none otherwise, so

      Σ_{c mod q₂} (Θ_K ∣ γ_c)(w) = Σ_k r_K(k)·e(kw/q₂) = Θ_K(w/q₂),

  and the trace `Γ₀(32|D|) → Γ₀(32n₀)` of `Θ_K(z)·32Θ_K(32z)` is `32·Θ_K(z)Θ_K(N'z)`,
  `N' = 32/q₂`. By `peterssonInnerCosetsMF_traceMF_right` no transitivity of traces is needed for
  the Petersson product. The odd part needs `localTraceSum` for a character `χ₂·χ_odd` whose
  `2`-part has conductor dividing the level.

Order of work:

1. the trace over the `2`-part (four or eight cosets) for general `D`: **in Lean**
   (`TunnellClassesTwoPart.lean`). For `|D| = q₁q₂`, `1 < q₁`, a level `N = e·q₂` every prime of
   which divides `D`, and `[Γ₀(Nq₁) : Γ₀(N|D|)] = q₂`,
   `qExpansion_traceMF_thetaKE1Prod_coeff_mul`: the trace `Γ₀(N|D|) → Γ₀(Nq₁)` of
   `Θ_K·E₁^{(N,D)}` has `k`-th coefficient `N·Σ_j a(k − ej)a(j)`, that is, it is
   `N·Θ_K(z)Θ_K(ez)`. The case `q₁ = 1` is `CentralValue32.qExpansion_traceMF_thetaKE1Prod_coeff`.
   At level `32`: `qExpansion_traceTwo_S_coeff` (`D = −4n`, `n` odd: `32Θ_K(z)Θ_K(8z)` on
   `Γ₀(32n)`), `qExpansion_traceTwo_U_coeff` (`D = −8m`, `m` odd: `32Θ_K(z)Θ_K(4z)` on
   `Γ₀(32m)`). The hypotheses are reduced accordingly (`TunnellClassesReduced.lean`):
   `TraceOddS n`, `TraceOddU m` are the identities for the trace `Γ₀(32n₀) → Γ₀(32)` of these two
   forms, with witnesses `traceOddS_one`, `traceOddU_one`, and
   `tunnell_central_value_mod8_eq_1_of_traceOdd`, `tunnell_central_value_even_of_traceOdd` give
   the central values from them (the Petersson product with a trace taken in two steps is the
   product with the whole trace, `peterssonInnerCosetsMF_traceMF_traceMF`);
2. the `q`-expansion of `tr^{32n₀}_{32}(Θ_K·V_{N'}Θ_K)` by the local sums at odd `q | D`
   (statement: `32·`(F)): **in Lean** (Section 8.1); the cosets are
   `Γ₀(32)/Γ₀(32n₀) ≅ P¹(ℤ/n₀)`, and for `γ ∈ Γ₀(32)` the matrix `γ⁻¹ mod |D|` is upper
   triangular modulo `q₂`, so `localF` factors as `χ₂(d)` times the local sum at `n₀`;
3. the Brandt side: coefficient `m ≤ 8` of `grossThetaS(N₀₀, N₀₁, N₁₀, N₁₁)` and
   `4·grossThetaU(N₀, N₁)` as the same genus sum; by the Sturm bound only `m ≤ 8` is needed.
   **Open**: this is the named hypothesis `GenusCountS n`, resp. `GenusCountU n'`
   (Section 8.2);
4. discharge `TraceOddS`, `TraceOddU` (after step 2 they are equivalent to step 3); the criterion for the two classes then follows as in
   `TunnellCongruentNumber` (non-vanishing ⟺ `a(n) ≠ 0`, resp. `b(n') ≠ 0`:
   `L_twist_eq_zero_iff_of_traceOddS`, `L_twist_eq_zero_iff_of_traceOddU` are in Lean, from the
   trace identities). The identification of `L(E_n, s)` with `L(f₃₂ ⊗ χ_{−4n}, s)` follows
   `TunnellCongruentNumber.congruentCurve_LFunction_eq` for odd `n`. For even `n = 2m` the
   equation `y² = x³ − 4m²x` has `Δ = 2¹²m⁶`, so the criterion `p¹² ∤ Δ` of
   `LFunction_baseChange_prime_pow_succ_of_additive` does not apply at `p = 2`; minimality at `2`
   needs the direct argument (a change of variables with `u = 2` forces `4 | r`, `2 | s`,
   `4 | t`, and then `16 | 4m²`).

### 8.1 The trace over the odd part (Lean)

`TunnellClassesLocal.lean`, `TunnellClassesOddCoeff.lean`, `TunnellClassesOddTrace.lean`,
`TunnellClassesGenus.lean`; no `sorry`, no `axiom`, no `native_decide`, no `decide +kernel`;
`#print axioms` of the theorems below gives `propext`, `Classical.choice`, `Quot.sound`.

Setting (`OddSplit`): fundamental discriminants `D = D₂·D_o < 0` with `gcd(D₂, D_o) = 1`,
`|D₂| > 1`, `χ_D = χ_{D₂}·χ_{D_o}` on integers; a level `L = e·|D₂|` prime to `D_o`. The general
statement is

    qExpansion_traceMF_odd_coeff :
      T = C·Θ_K(z)Θ_K(ez) on Γ₀(L·|D_o|)   ⟹
      coeff_m( tr^{L|D_o|}_{L} T ) = C · oddTraceRHS e D D_o χ_{D₂} m        (all m),

and its two instances at `L = 32`, composed with the trace over the `2`-part, are

    qExpansion_traceOddS_coeff (n ≡ 1 mod 4) :
      coeff_m( tr^{32n}_{32} tr^{32·4n}_{32n} (Θ_K·E₁^{(32,−4n)}) ) = 32·genusSumS n m,
    qExpansion_traceOddU_coeff (n' ≡ 1 mod 4) :
      coeff_m( tr^{32n'}_{32} tr^{32·8n'}_{32n'} (Θ_K·E₁^{(32,−8n')}) ) = 32·genusSumU n' m.

The steps:

1. `traceMF_apply_eq_avg`: for `gcd(L, b) = 1` the trace `Γ₀(Lb) → Γ₀(L)` is the average over
   `SL₂(ℤ/b)` of the slashes by lifts in `Γ₀(L)` (surjectivity of `Γ₀(L) → SL₂(ℤ/b)`, the Borel
   subgroup as stabiliser).
2. `localF_map_of_dvd`: for `q = ab`, `gcd(a, b) = 1`, `χ = χ₁χ₂` and a matrix whose lower left
   entry is divisible by `a`, the local sum `localF q χ` factors by the Chinese remainder theorem
   into the Borel value at `a` (`localF_of_apply_one_zero`: a value of `χ₁` times its Gauss sum)
   and the local sum at `b`. Applied to `Θ_K ∣ γ`, `γ ∈ Γ₀(L)`: `thetaKCoeff_map_eq_oddCoeff`,
   the coefficients are those of a theta series of the odd modulus `|D_o|` twisted by `ψ = χ_{D₂}`.
   No evaluation of a Gauss sum is used: the relation
   `G(χ_D) = χ_{D₂}(|D_o|)χ_{D_o}(|D₂|)·G(χ_{D₂})G(χ_{D_o})` is the same factorisation at the
   identity matrix (`OddSplit.gaussSum_eq`).
3. `thetaKProd_slash_eq_conjScale`, `thetaKProd_slash_hasSum_odd`: the second factor `Θ_K(ez)`
   slashed by `γ` is `Θ_K` slashed by the conjugate of `γ` by `diag(e, 1)`; the product has a
   `q^{1/|D_o|}`-expansion whose coefficients are sums of products of the twisted coefficients.
4. `oddAvg_of_eq_zero` (boundary), `oddAvg_mul_mul_eq_genusTermTw` (interior): the average over
   `SL₂(ℤ/D_o)`. The interior uses the corpus evaluation of the local trace sums at the primes
   of `D_o` (`localTraceSum_eq_prod_primeDiscrsOf`) with the weights `ψ`
   (`sum_divisors_localTraceSum_twist`): this is where the genus characters of the odd part
   appear, and why the weight `ψ(k/d)` sits on the factor `χ_{D₂'}`.
5. `sum_oddAvg_eq_oddTraceRHS`, `qExpansion_traceMF_odd_coeff`: assembly.
6. `traceMF_thetaKE1Prod_apply_eq_thetaKProd`: the trace over the `2`-part as a pointwise
   identity, `tr^{N|D|}_{Nq₁}(Θ_K·E₁^{(N,D)}) = N·Θ_K(z)Θ_K(ez)`, including `q₁ = 1`; so the
   instances hold at `n = 1`, `n' = 1` as well.

Two features differ from the case of level prime to `D` (`grossTraceRHS`):

- the boundary term is `c₀(r_K(m) + [N' | m]·r_K(m/N'))`, half of Gross's. `Θ_K ∣ γ` has a
  constant term only if the lower left entry `c` of `γ` has `gcd(c, |D|) ∈ {|D|, 1}` (the cusps
  `∞` and `0` of `Θ_K`); for level prime to `D` the cosets with `c` invertible modulo `|D|`
  contribute a second copy of the boundary, and in `Γ₀(32)` they do not occur, `c` being `0`
  modulo `|D₂|` (`oddAvg_of_eq_zero`: only the upper triangular classes of `SL₂(ℤ/D_o)`
  contribute). This is the factor `1/2` of Section 5.3 on the level of the trace;
- the genus characters are those of `D_o` only; the character at `2` enters as the fixed twist
  `ψ`.

### 8.2 What is left: the coefficient side

With 8.1, each trace identity is equivalent to nine identities of complex numbers:

    GenusCountS n  :  ∀ m < 9,  sturmS(N₀₀, N₀₁, N₁₀, N₁₁; m) = 32·genusSumS n m,
    GenusCountU n' :  ∀ m < 9,  sturmU(N₀, N₂; m)             = 32·genusSumU n' m,

`N_{st} = |embSType n s t|`, `N_r = |embUType (2n') r|` the embedding numbers by type at `2`
(Section 3), `sturmS`, `sturmU` the polynomials of Section 5.5.

- `traceOddS_iff_genusCountS`, `traceOddU_iff_genusCountU` (Lean): `TraceOddS n ⟺ GenusCountS n`,
  `TraceOddU n' ⟺ GenusCountU n'`.
- `genusCountS_one`, `genusCountU_one` (Lean): the identities hold at `n = 1`, `n' = 1`.
- `tunnell_central_value_mod8_eq_1_of_genusCountS`, `tunnell_central_value_even_of_genusCountU`,
  `L_twist_eq_zero_iff_of_genusCountS`, `L_twist_eq_zero_iff_of_genusCountU` (Lean): Tunnell's
  formulas `L(f₃₂ ⊗ χ_{−4n}, 1) = a(n)²ϖ/(4√n)`, `L(f₃₂ ⊗ χ_{−8n'}, 1) = b(n')²ϖ/(2√(2n'))` and
  the vanishing criteria, from `GenusCountS n`, resp. `GenusCountU n'`.
- Computed: `GenusCountS n`, `GenusCountU n'` for all squarefree `n ≡ 1 (mod 8)`,
  `n' ≡ 1 (mod 4)` up to `520`, and the same identities for `m ≤ 24`
  (`tunnell_classes_interface.py`).

The hypotheses name no modular form, no trace and no `L`-value: the left side counts
representations by five quaternary and two ternary forms, the right side is a class number and
divisor sums of quadratic characters. Their content is the analogue of Gross's Proposition 6.4
(recalled) for the orders `S`, `U`: the number of triples `(α, β, b)`, `α`, `β` embeddings of
`𝒪_K` of types `g`, `h` and `b` an element of reduced norm `m` of the ideal joining the classes
`g`, `h`, counted through the decomposition `b = b₊ + b₋` of the bimodule `B = K ⊕ Kj` under
`α ⊗ β`.

Single identities contained in them:

- `m = 0`: `(ΣN)² = 64c₀²`, that is `#{x² + 8p² + 8r² = n} = 4h(−4n)/u`, resp.
  `#{y² + 4b² + 2c² = n'} = 2h(−8n')`. These are Gauss's three-squares theorem
  `r₃(n) = 12h(−4n)`, `r₃(2n') = 12h(−8n')` for these classes (the corpus has it as
  `S73.LegendreThreeSquares.gauss`, in terms of Hurwitz class numbers); the link to
  `thetaKConstTerm` through the class number formula has not been written out.
- `6·(m = 1) − (m = 5)`: `4(6F(1) − F(5)) = 4a(n)²`, resp. `8b(n')²`. This single identity
  carries the central value.

The inert-case development of the same step (`GrossHeightTunnellOrders`, `…ClK`, `…Fiber`,
`GrossHeightTunnell`, about 12 000 lines) is written for the two orders `R₁`, `R₂`, for `2` inert
in `K` and for `grossTraceRHS`; its ideal-theoretic part (ideal class counts against `r_K`,
genus characters, the class number formula) is general, its local analysis at `2` and its fibre
counts are not.

### 8.3 The Hecke operator `T₅` does not shorten the route

Only the `f₃₂`-component of the trace enters the central value, and on `M₂(Γ₀(32))` it is read
off from two coefficients, `(6g₁ − g₅)/8` (Section 5.5). One could therefore hope to replace the
nine identities by the single one `6F(1) − F(5) = a(n)²`. This needs
`(T₅ − 6)·M₂(Γ₀(32)) ⊂ ℂ·f₃₂` for the trace itself, that is, either `dim M₂(Γ₀(32)) = 8` with a
basis of eigenforms, or the identities `F(5m) + 5F(m/5) − 6F(m) = (F(5) − 6F(1))·a_{f₃₂}(m)`,
`m < 9`. The corpus has the Sturm bound (nine coefficients; the form
`η(32z)⁸/η(16z)⁴ = q⁸ + …` shows that eight do not suffice) and not the dimension; the second
alternative is nine identities in the genus sums up to argument `40`, no smaller than
`GenusCount`. Neither the trace side, which is uniform in `m`, nor the count of 8.2 becomes
shorter. The route was not taken.

## 9. Tables

`n ≡ 1 (mod 8)`, squarefree, `n ≤ 200` (`tunnell_classes_cycles.py`; the script covers `n ≤ 520`):

| `n` | `h(−4n)` | `a(n)` | `N₀₀` | `N₁₁` | `N₁₀ = N₀₁` |
|---|---|---|---|---|---|
| 1 | 1 | 1 | 2 | 0 | 0 |
| 17 | 4 | −4 | 0 | 8 | 4 |
| 33 | 4 | 4 | 8 | 0 | 4 |
| 41 | 8 | 0 | 8 | 8 | 8 |
| 57 | 4 | 4 | 8 | 0 | 4 |
| 65 | 8 | 0 | 8 | 8 | 8 |
| 73 | 4 | 4 | 8 | 0 | 4 |
| 89 | 12 | −4 | 8 | 16 | 12 |
| 97 | 4 | −4 | 0 | 8 | 4 |
| 105 | 8 | −8 | 0 | 16 | 8 |
| 113 | 8 | 8 | 16 | 0 | 8 |
| 129 | 12 | −4 | 8 | 16 | 12 |
| 137 | 8 | 0 | 8 | 8 | 8 |
| 145 | 8 | 0 | 8 | 8 | 8 |
| 161 | 16 | 0 | 16 | 16 | 16 |
| 177 | 4 | 4 | 8 | 0 | 4 |
| 185 | 16 | 8 | 24 | 8 | 16 |
| 193 | 4 | −4 | 0 | 8 | 4 |

`n = 2n'`, `n' ≡ 1 (mod 4)`, squarefree, `n ≤ 210`:

| `n` | `h(−4n)` | `b(n')` | `N₀` | `N₁` |
|---|---|---|---|---|
| 2 | 1 | 1 | 2 | 0 |
| 10 | 2 | 2 | 4 | 0 |
| 26 | 6 | −2 | 4 | 8 |
| 34 | 4 | 0 | 4 | 4 |
| 42 | 4 | −4 | 0 | 8 |
| 58 | 2 | 2 | 4 | 0 |
| 66 | 8 | −4 | 4 | 12 |
| 74 | 10 | 2 | 12 | 8 |
| 82 | 4 | 4 | 8 | 0 |
| 106 | 6 | −2 | 4 | 8 |
| 114 | 8 | 4 | 12 | 4 |
| 122 | 10 | 2 | 12 | 8 |
| 130 | 4 | 4 | 8 | 0 |
| 138 | 8 | 0 | 8 | 8 |
| 146 | 16 | −4 | 12 | 20 |
| 154 | 8 | 0 | 8 | 8 |
| 170 | 12 | 4 | 16 | 8 |
| 178 | 8 | −4 | 4 | 12 |
| 186 | 12 | −4 | 8 | 16 |
| 194 | 20 | 0 | 20 | 20 |
| 202 | 6 | −2 | 4 | 8 |
| 210 | 8 | 0 | 8 | 8 |

In every row `N₀₀ + 2N₁₀ + N₁₁ = 4h/u`, resp. `N₀ + N₁ = 2h`: the cycle has `h` points.
The count vanishes at `n = 41, 65, 137, 145, 161` and at `n = 34, 138, 154, 194, 210`; these are
congruent numbers (`41` is the area of the triangle with sides `40/3, 123/20, 881/60`),
consistent with Tunnell's theorem.

## 10. Open points

- (15 Dec 2026) The curve form `L(E_n, 1) = a(n)²ϖ/(4√n)`, `b(m)²ϖ/(2√(2m))` for these two classes,
  and Tunnell's formula and criterion for every squarefree `n`: `docs/TUNNELL-ALL-N.md`
  (`TauTrack/CentralValue32/TunnellAllN.lean`).
- (T_S), (T_U): closed in Lean on 15 Dec 2026 by the Hurwitz-order route of Section 11
  (`FineBoundary`, `FineInteriorS/U` from `GlueCount` and `GenusArith`, both proved); the two
  central value formulas are unconditional (§11.4). The coefficient side `GenusCountS n`,
  `GenusCountU n'` (Section 8.2) follows from `FineInteriorS/U` (`genusCountS_of_fineInteriorS`,
  `genusCountU_of_fineInteriorU`).
- Witnesses of `GenusCountS`, `GenusCountU` in Lean at a discriminant with non-trivial odd part
  (`n = 17`, `n' = 5`): they need the values of `χ_{17}`, `χ_5`, the class numbers
  `h(−68) = 4`, `h(−40) = 2` through `B_{1,χ}`, and `primeDiscrsOf` evaluated; not done.
- (C_S), (C_U), (F): written proofs. They are not needed for the Lean route of Section 8, which
  works with embedding numbers by type and never forms the cycle; they are the conceptual
  content and identify the constant `1/2`.
- Proposition 3.2 (`N₀₀ + N₁₁ = N₀₁ + N₁₀` for `n > 1`).
- The identification of the factor `1/2` with the local factor of the general Gross–Zagier/
  Waldspurger formula at a prime dividing level and discriminant was recalled from the
  literature and not re-derived.
- The level-64 route (Section 7) has only its cycle computation.

## 11. The coefficient side: construction sheet (14 Dec 2026)

This section is the working sheet for `GenusCountS n`, `GenusCountU m` (Section 8.2). It records
the objects, the maps, what exists in the corpus in general form, and the order of work. Numerical
checks quoted here are exact and were run on 14 Dec 2026 (`scripts/numerics/tunnell_classes_hurwitz.py`
once promoted; scratch runs before that).

### 11.1 The interface (H): a count in the Hurwitz order

Write `𝒪` for the Hurwitz order, `P = (1+i)𝒪`, `E(N)` for the pure elements of `𝒪` of reduced norm
`N` (integer vectors of norm `N` in `ℤ³`). For `α, β ∈ E(N)` and `b ∈ 𝒪` put

  `y₊ = αb + bβ`,  `y₋ = αb − bβ`,  `nrd y₊ + nrd y₋ = 4N·nrd b`,  `αy₊ = y₊β`,  `αy₋ = −y₋β`.

**(H)** For `N = n ≡ 1 (mod 8)` squarefree, resp. `N = 2m'`, `m' ≡ 1 (mod 4)` squarefree, and
every `m ≥ 0`:

  `#{(α, β, b) : α, β ∈ E(N), b ∈ 𝒪, nrd b = m, 32 | nrd(αb − bβ)} = 576 · genusSum(m)`,

with `genusSum = genusSumS n`, resp. `genusSumU m'`. The orders `S`, `U`, their ideal classes, the
Gram matrices and the types are absent from (H). Checked for `n ∈ {1, 17, 33, 41}` and
`m' ∈ {1, 5, 13, 17, 21, 29, 33, 37, 41}`, `m ≤ 5`. The fine form, also checked: for `n₁, n₂ ≥ 1`,

  `#{(α, β, b) : nrd y₊ = 4n₁, nrd y₋ = 32n₂} = 576 · genusTermTw(8; n₁, n₂)`   (class `S`).

The factor `576 = 24²` is `|𝒪ˣ|²`: `|E(N)| = 24·h/w`, and at `m = 0` (H) reads
`|E(N)|² = 576·(h/w)²`, which is Gauss's three-squares theorem.

### 11.2 Stage I: (H) implies `GenusCount` (local at 2, finite)

* `E(n) = A ⊔ ωAω⁻¹ ⊔ ω²Aω⁻²`, `A` the vectors with odd first coordinate, `A ≅ embS n` by
  `(x, p, r) ↦ x i + 2p(j+k) + 2r(j−k)`; `(α, β, b) ↦ (uαu⁻¹, vβv⁻¹, ubv⁻¹)` for units `u, v`
  preserves the count, so the count over `E × E` is `9` times that over `A × A`. For `U`:
  `E(2m') ` is `6` copies of `embU` (which coordinate is even; `a₁ ≡ ±a₂ (mod 4)`), factor `36`.
* For `y ∈ 𝒪`: `32 | nrd y ⟺ y ∈ P⁵ ⟺` the doubled coordinates `Y = 2y` satisfy `8 | Y_i`,
  `16 | ΣY_i`. Hence `L(α, β) = {b ∈ 𝒪 : αb − bβ ∈ P⁵}` is a lattice containing `4𝒪`, depending only
  on `α, β` modulo the pure part of `P⁵`: on `(x mod 8, p mod 2, r mod 2)` for `S`
  and `(y mod 4, b mod 2, c mod 4)` for `U`.
* `S`: `128` compatible residue pairs, `8` lattices (the two-sided `S`-ideals of unit norm),
  indexed by a group `ℤ/4 × ℤ/2`: `L(ρ, ρ') = L_{g(ρ') − g(ρ)}`. Each lattice has a `ℤ`-basis of
  Lipschitz quaternions with Gram matrix **equal** to `gramS.G`, `gramSa.G` or `gramSab.G`
  (two, four, two lattices), so the shells are those already in Lean. The Gram type is
  `c(α) + c(β)` for the **refined type** `c(α) = (p, r) mod 2` if `x ≡ 1 (mod 4)` and `(r, p)` if
  `x ≡ 3 (mod 4)`; the unrefined type fails (`n = 17`, `α = (3,−2,−2)`, `β = (−3,−2,−2)`). The
  refined counts are `N'₀₀ = N₀₀`, `N'₁₁ = N₁₁`, `N'₀₁ = N'₁₀ = N₀₁` (Proposition 3.1), so
  `Σ_{α,β ∈ A} r_{c(α)+c(β)}(m) = 2·sturmS(N; m)`.
* `U`: `32` compatible residue pairs, `4` lattices, Gram matrices equal to `gramU.G` (two) or
  `gramUJ.G` (two), type sum `c/2 mod 2`; `Σ_{α,β ∈ embU} r(m) = sturmU/2`.

**Status (14 Dec 2026): Stage I is in Lean.** Files `TunnellClassesHurwitz.lean` (common part:
`Glue`, `exists_nrd_iff_glue`, shift lemmas, `shell_lattice`, `commSet`, `hurwitzCount`, the
rotation by `ω` and the reflection by `i`), `TunnellClassesHurwitzS.lean`,
`TunnellClassesHurwitzU.lean`:

* `classS_fin`, `classU_fin` (`decide +kernel`, light): for every compatible pair of residue
  classes the lattice `Glue` is `{w : 4 ∣ N_k w}` for the tabulated `k` (`idxS`, `idxU`), and the
  Gram type is the sum of the refined types. The lattice index is a lookup table (the labelling
  by `ℤ/4 × ℤ/2` suggested above was not used).
* `hurwitzCount_S : hurwitzCount n m = 18·sturmS(N₀₀, N₀₁, N₁₀, N₁₁; m)` (`n ≡ 1 (mod 8)`, `m < 9`);
  `hurwitzCount_U : hurwitzCount (2m) k = 18·sturmU(N₀, N₂; k)` (`m ≡ 1 (mod 4)`, `k < 9`).
* `HurwitzCountS n : ∀ m < 9, hurwitzCount n m = 576·genusSumS n m` and `HurwitzCountU m`;
  `genusCountS_of_hurwitzCountS`, `genusCountU_of_hurwitzCountU`.

**The reduction of (H) to intertwiner counts is in Lean** (`TunnellClassesHurwitzFine.lean`,
`TunnellClassesHurwitzReduce.lean`): with `y± = αb ± bβ`,
`fineCount N k₊ k₋ = #{(α, β, b) : nrd y₊ = k₊, nrd y₋ = k₋}`,

* `nrd_add_nrd_sub : nrd y₊ + nrd y₋ = 4N·nrd b`; `hurwitzCount_eq_sum_fineCount :
  hurwitzCount N m = Σ_j fineCount N (4Nm − 32j) (32j)`; `fineCount_swap` (`β ↦ −β`);
* `hurwitzCount_zero_eq : hurwitzCount N 0 = 576·c₀²` (Gauss's theorem `S73.LegendreThreeSquares.
  gauss'`, `H(N) = 0` for `N ≡ 1, 2 (mod 4)`, and the class number formula: `r₃(N) = 24c₀`);
* `rK_two_mul : r_K(2m) = r_K(m)` for even `D`;
* `hurwitzCount_of_fine`: the assembly in the shape of formula (F);
* the two remaining statements, as named hypotheses:
  - `FineBoundary N : ∀ m ≥ 1, fineCount N (4Nm) 0 = 576·c₀·r_K(m)` (the triples with `αb = bβ`);
  - `FineInteriorS n : ∀ m, n₁, n₂ ≥ 1, n₁ + 8n₂ = mn → fineCount n (4n₁) (32n₂) =
    576·genusTermTw 8 (χ₋₄) n₁ n₂`, and `FineInteriorU m : … n₁ + 4n₂ = km →
    fineCount (2m) (8n₁) (32n₂) = 576·genusTermTw 4 (χ₋₈) n₁ n₂`;
* `tunnell_central_value_mod8_eq_1_of_fine`, `tunnell_central_value_even_of_fine`: Tunnell's
  formulas from `FineBoundary` and `FineInteriorS/U` alone.

`scripts/numerics/tunnell_classes_hurwitz.py` asserts (Z), (B), (I), (H) and the Stage I identity
(T) exactly as stated in Lean, for all squarefree `n ≡ 1 (mod 8)`, `n ≤ 220` and `n = 2m`,
`m ≡ 1 (mod 4)`, `m ≤ 110`, `m = 1..8` (includes `n = 105, 165` with three odd primes).

### 11.3 Stage II: the generic count (H)

General `N` squarefree, `N ≡ 1, 2 (mod 4)`, `N > 1`, `D = −4N`, `K = ℚ(√D)`, `R = ℤ[√−N]`,
`w = 2`. Corpus, in general form (S73 route B): `OptimalEmbeddingsPic` (the action of invertible
fractional ideals on `𝒪ˣ`-classes of optimal embeddings, `𝒪φ(𝔞) = 𝒪a`, `[𝔞]φ = aφa⁻¹`, Lemma L
`𝒪φ(𝔞) ∩ φ(K) = φ(𝔞)`, freeness), `HurwitzOrbitsQuadratic` (transitivity for `D ≡ 0 (mod 4)`:
`card_orbits_ramified`), `GrossGenus`/`GrossGenusTheory` (genus characters on `Cl(K)`,
`Σ_A χ_S(A)·ν(A, n) = r_{D₁,D₂}(n)`, squares = kernel of the genus characters, `|Cl[2]|`).

1. **Intertwiners.** If `𝒪φ(𝔞) = 𝒪a` and `ψ = aφa⁻¹`, then
   `{y ∈ 𝒪 : ψ(x)y = yφ(x)} = {aφ(s) : s ∈ 𝔞⁻¹}` (`aφ(s) ∈ 𝒪 ⟺ 𝒪φ(s𝔞) ⊆ 𝒪 ⟺ s𝔞 ⊆ R`), and
   `nrd(aφ(s)) = N(s𝔞)`. So `#{y : nrd y = k} = w·ν([𝔞], k)`.
2. **Norm of the generator.** `nrd a = N(𝔞)`: `N(𝔞) | nrd a` from `𝔞𝔞̄ = (N𝔞)` and integrality of
   traces; `𝒪φ(𝔞𝔞̄) = 𝒪a'a` gives `nrd a · nrd a' = N(𝔞)²`.
3. **The class of `−φ`.** `Hom⁻(α, β) = Hom⁺(α, −β)`, `cl_α(−β) = c_α·cl_α(β)⁻¹`,
   `c_α = [J(z)]` for `z ⊥ α`; `χ_P(c_α) = χ_P(−1)` for odd `P` (norms `a₁² + a₂² ≡ −a₃² mod p`),
   and `c_{[𝔞]α} = c_α[𝔞]⁻²`.
4. **Gluing.** `b ∈ 𝒪 ⟺ α(y₊ + y₋) ∈ 2N𝒪`. At `2` this is automatic under the norm conditions.
   For odd `p | N` and an integer `c`: say `(y₊, y₋)` is `c`-glued at `p` if `α(y₊ + c·y₋) ∈ p𝒪`.
   * (i) If `p | nrd y₊ + nrd y₋`, the pair is glued for `c = 1` or `c = −1`; for both iff
     `p | nrd y₊`. Proof without local matrix algebras: Lemma P (`w ∈ Hom^±`, `p | nrd w` ⟹
     `αw ∈ p𝒪`, from 1. and `𝔭 | 𝔟`), the comparison pair `b₁ = e_i·y₊` with `p ∤ a_i`
     (`y₊(b₁) = −2a_i y₊`, `y₋(b₁) = [α, e_i]y₊`), and `v·v̄₁ ∈ ℤ[α]` for `v, v₁ ∈ Hom⁻`.
   * (ii) With `𝒪t = 𝒪p + 𝒪α`, `𝒪s = 𝒪p + 𝒪β` (`nrd t = nrd s = p`),
     `Φ_p : (α, β, y₊, y₋) ↦ (tαt⁻¹, sβs⁻¹, ty₊s⁻¹, ty₋s⁻¹)` preserves integrality, norms, the
     ideal classes, gluing at the other primes, and reverses the sign at `p`
     (`βs̄ ∈ p𝒪`, `t·x ∈ p𝒪` when `αx ∈ p𝒪`). So the `2^{t_odd}` sign patterns are equidistributed
     over `Σ_{α,β}`, and the glued pairs number `2^{|T|}/2^{t_odd}` of all pairs, `T` the odd
     primes of `N` dividing `n₁`.
5. **Assembly.** `Σ_{α,β} #Hom⁺_{k₊}·#Hom⁻_{k₋} = 12·2^{t_odd}·48·Σ_{C₁C₂c ∈ Cl²} ν(C₁,·)ν(C₂,·)`;
   the powers of `𝔭₂` in `k₊ = 4n₁`, `k₋ = 32n₂` shift the class by `[𝔭₂]^5` (class `S`), which
   is the twist `χ_{D₁}(−8)`; the twisted form of `grossTraceInterior_eq_sum_classPairs` (odd prime
   discriminants only) turns the class-pair sum into `genusTermTw`.
6. **Boundary.** `y₋ = 0`: `Σ_{α,β} #{b : αb = bβ, nrd b = m} = |E|·24·R(m) = 576·(h/w)·R(m)`;
   `y₊ = 0` likewise with `R(m) = R(m/8)`; `m = 0`: `|E|² = (24h/w)²`.

### 11.4 Status of Stage II in Lean (14–15 Dec 2026, branches `deep/tunnell-odd`, `deep/tunnell-glue`)

**Proved, no hypotheses.**

* `fineBoundary` (`TunnellClassesHurwitzBoundary.lean`): `FineBoundary N` for every `N > 1`,
  `N ≡ 1, 2 (mod 4)`, `D = −4N` fundamental. For fixed `β`, `α` is determined by `b`
  (`sum_ncard_eq_interSet`); the intertwiners `b` of norm `m` are `u·g_𝔞` with `u ∈ 𝒪ˣ` and
  `𝔞` running over the ideals of norm `m` (`interPair`, bijective), so the count is
  `24·r_K(m)·|E(N)| = 576·c₀·r_K(m)`.
* `genusCountS_of_fineInteriorS`, `tunnell_central_value_mod8_eq_1_of_fineInteriorS`,
  `genusCountU_of_fineInteriorU`, `tunnell_central_value_even_of_fineInteriorU`
  (`TunnellClassesHurwitzMain.lean`): Tunnell's formulas for the two classes from the interior
  counts `FineInteriorS`/`FineInteriorU` alone.
* Step 1 for a fixed pair (`TunnellClassesHurwitzHom.lean`): `exists_actsI`, `actsI_class_eq`
  (the class `[a : c]` of `𝔦` with `[𝔦]φ_c = φ_a` exists and is unique), `exists_sigma`
  (`y = gφ_c(σ)`, `σ𝔦` integral of norm `nrd y`), `ncard_homSet`:
  `#{y ∈ 𝒪 : φ_a y = yφ_c, nrd y = k} = 2·ν([a : c], k)`.
* The pair count (`TunnellClassesHurwitzPairs.lean`): `intertwinerPairCount N k₊ k₋ =
  Σ_{a,c} #Hom⁺_{k₊}(a, c)·#Hom⁻_{k₋}(a, c)` with `Hom⁻(a, c) = Hom⁺(−a, c)`
  (`mem_homSet_neg`), `intertwinerPairCount_eq` (`= Σ 4ν([a : c], k₊)ν([−a : c], k₋)`),
  and the genus expansion `sum_classPairs_isSquare`:
  `2^t·Σ_{XYW ∈ Cl²} ν(X, k₁)ν(Y, k₂) = Σ_S χ_S(W)·r_S(k₁)·r_S(k₂)`.
* Step 3 (`TunnellClassesHurwitzClasses.lean`): `classOf_trans` (`[a : c] = [e : c]·[a : e]`),
  `classOf_neg` (`[−a : −c] = [a : c]⁻¹`, from `φ_{−a} = φ_a ∘ σ` and `[𝔦̄] = [𝔦]⁻¹`),
  `classOf_eq_classOf_iff` (equal classes ⟺ `𝒪ˣ`-conjugate embeddings),
  `card_stabilizer_embV` (stabiliser `±1`), `card_orbit_embV` (orbits of size 12),
  `card_fiber_classOf` and `sum_classOf`: `Σ_{a ∈ E(N)} f([a : c]) = 12·Σ_X f(X)`.
* Assembly over the class group (`TunnellClassesHurwitzAssembly.lean`): `pairCount_eq_genus`:
  for any base `c₀ ∈ E(N)` and `W = [−c₀ : c₀]`,
  `Y(k₊, k₋) = 288·Σ_{S ⊆ P(D)} χ_S(W⁻¹)·r_S(k₊)·r_S(k₋)` (all prime discriminants of `D`),
  from `[−a : c] = [−c : c][a : c]⁻¹`, `[−c : c] = W·[c : c₀]⁻²`, the two 12-to-one sums,
  `sum_mul_self` (squaring is `|Cl[2]|`-to-one onto `Cl²`) and `2|Cl[2]| = 2^t`.

* Genus characters of `W` (`TunnellClassesHurwitzGenusW.lean`): `genusChar_W_odd`:
  `χ_P(W) = χ_P(−1)` for every odd prime discriminant `P | D`. For `z = c₀ × e_i` with
  `p ∤ c₀,i`, `pureQ z` anticommutes with `pureQ c₀` (`pureQ_neg_mul_of_dot`), so by
  `exists_sigma` the class `W` contains an integral ideal of norm `|z|² = N − c₀,i² ≡ −c₀,i²
  (mod p)` (`exists_ideal_classOf_neg`), and `genusChar_mk0_eq_chiD` applies.
* The conditional interior (`TunnellClassesHurwitzInterior.lean`): `fineCount_eq_of_glue_arith`,
  `fineInteriorS_of_glue_arith`, `fineInteriorU_of_glue_arith`,
  `tunnell_central_value_mod8_eq_1_of_glue_arith`, `tunnell_central_value_even_of_glue_arith`:
  Tunnell's formulas for both classes from the two named hypotheses `GlueCount` (item 3 below)
  and `GenusArith` (item 2 below, stated for every class `W` with `χ_P(W) = χ_P(−1)` at the odd
  `P`).
* **Tunnell's formulas for both classes, unconditional** (`TunnellClassesHurwitzGlue.lean`,
  15 Dec 2026): `tunnell_central_value_mod8_eq_1` (`n ≡ 1 (mod 8)`, `n > 1`, `−4n`
  fundamental: `L(f₃₂ ⊗ χ_{−4n}, 1) = a(n)²·ϖ/(4√n)`) and `tunnell_central_value_even`
  (`m ≡ 1 (mod 4)`, `−8m` fundamental: `L(f₃₂ ⊗ χ_{−8m}, 1) = b(m)²·ϖ/(2√(2m))`), from
  `glueCount_S`, `glueCount_U` and `genusArith_S`, `genusArith_U`; axioms `propext`,
  `Classical.choice`, `Quot.sound`. Classical sources: Tunnell (1983); Gross (1987).
* The gluing count (`TunnellClassesHurwitzGlueLocal.lean`, `TunnellClassesHurwitzGlueFlip.lean`,
  `TunnellClassesHurwitzGlue.lean`). General form `glueCount_general`: for `2N = 2^e·Do`, `Do`
  odd squarefree, `4^e ∣ N·k₊`, `4^e ∣ N·k₋`, `Do ∣ k₊ + k₋`,
  `fineCount N k₊ k₋·2^{|T|} = intertwinerPairCount N k₊ k₋`, `T` the primes of `Do` not dividing
  `k₊`; `glueCount_of` turns it into `GlueCount N c L Do` (`cL = 32`, `4^e ∣ N·c`,
  `4^e ∣ 32N`), with `|T| = cardT'` by `card_filter_primeDiscrsOf`. Steps:
  - `ncard_fineSet`: `b ↦ (αb + bβ, αb − bβ)` is a bijection from the fine set onto the pairs
    `(y₊, y₋) ∈ Hom⁺_{k₊} × Hom⁻_{k₋}` with `α(y₊ + y₋) ∈ 2N𝒪` (`HDvd`), inverse
    `−α(y₊ + y₋)/2N`; `ncard_XSet_sep` writes `Σ_{a,c}` as one count of quadruples
    `(α, β, y₊, y₋)`.
  - At `2` (`hdvd_two_pow_of_nrd`, `hdvd_two_pow_glue`): `4^e ∣ nrd y ⇒ y ∈ 2^e𝒪` in the Hurwitz
    order. At the primes `p ∣ Do` dividing `k₊` (`glue_dvd`, Lemma P): `p ∣ nrd y ⇒ αy ∈ p𝒪`,
    with an auxiliary intertwiner `αx − εxβ` (`x ∈ {1, i, j, k}`) of norm prime to `p`
    (`exists_aux_hom`; otherwise `a_i c_i ≡ 0` for all `i`, impossible for two nonzero isotropic
    vectors mod `p`, `isotropic_disjoint_support`); then `y ē` anticommutes with `α`, is pure,
    orthogonal and isotropic mod `p`, hence parallel to `a` (`cross_eq_zero_of_isotropic`).
    Assembly by `hdvd_of_squarefree` (`fine_iff`).
  - Exactly one sign at `p ∤ k₊` (`glue_sign`): with `U = y₋ȳ₊`, `α(y₊ ± y₋)ȳ₊ = k₊a ± a × U`,
    and of `k₊a ± a × U` exactly one vanishes mod `p` (`cross_sign_of_isotropic`).
  - The flip (`TunnellClassesHurwitzGlueFlip.lean`): `V_p(α) = {t ∈ 𝒪 : nrd t = p, αt ∈ p𝒪} =
    ḡ·𝒪ˣ` with `𝒪g = 𝒪α + 𝒪p` (`exists_gen_Vp`, class number one); the kernel lemma
    `hdvd_star_mul` (`αt, αv ∈ p𝒪 ⇒ t̄v ∈ p𝒪`, from `α = w t̄`, `nrd w = N/p`); the involution
    `iota` of the decorated quadruples `(α, β, y₊, y₋; t, s)`,
    `(t̄αt/p, s̄βs/p, t̄y₊s/p, t̄y₋s/p; t̄, s̄)`, keeps `α(y₊ + y₋) ∈ q𝒪` for `q ≠ p`
    (`sgn_iota_iff_of_coprime`) and exchanges it with its negation at `p` (`sgn_iota_iff_p`);
    the decorations number `|𝒪ˣ|²` over each quadruple (`ncard_EBase`), so the two halves are
    equinumerous (`ncard_flip`, `ncard_sgn_flip`).
  - `two_pow_mul_ncard`: an even split at each `p ∈ T`, relative to every set of conditions at
    the other primes of `T`, gives `2^{|T|}·#{glued} = #{all}`.
* The genus arithmetic (`TunnellClassesHurwitzGenusArith.lean`): `genusArith_of_split` proves
  `GenusArith c L Do χ_E` for every splitting `D = E·Do` with `E` an even prime discriminant,
  `Do` odd, `c = 2^j`, `cL = 32`; `genusArith_S` (`D = −4n`, `c = 4`, `L = 8`, `w = χ₋₄`) and
  `genusArith_U` (`D = −8m`, `c = 8`, `L = 4`, `w = χ₋₈`) are the two instances Tunnell's
  theorems use. Steps: `primeDiscrsOf_eq_insert` (`P(E·Do) = {E} ∪ P(Do)`, by uniqueness of the
  factorisation into prime discriminants); the non-dependent forms `chiSet`, `rSet`, `rTw`,
  `gChar` (`genusPairSum_eq`, `genusTermTw_eq`); `pairTerm_compl` (complement symmetry from the
  product formula `prod_gChar_eq_one` and `rSet_comm`); `rSet_insert_two_pow`
  (`r_{S, {E} ∪ T}(2^j n) = χ_S(2^j)·r̃_{S,T}(n)`, via `sum_divisors_two_pow_mul`: the codivisor
  must be odd since `χ_E(2) = 0`); `oddTerm_insert` and `sum_powerset_eq_two_pow_mul` for (Q3).

**Between `pairCount_eq_genus` and `FineInteriorS/U`** (all three items now proved).

1. (Done: `genusChar_W_odd`.)
2. (Done: `genusArith_S`, `genusArith_U`, general form `genusArith_of_split`.)
   *Arithmetic* (`GenusArith`) (finite identities of divisor sums): the involution `S ↦ P(D) \ S` fixes
   each term (`r_{D₁,D₂} = r_{D₂,D₁}`, `χ_{S^c}(W) = χ_S(W)`), so the sum is twice the sum over
   `S` of odd prime discriminants; for such `S`,
   `r_{D₁, D/D₁}(4n₁) = r̃_{D₁,D₂}(n₁)`, `r_{D₁, D/D₁}(32n₂) = χ_{D₁}(2)·r̃_{D₁,D₂}(n₂)` (class S,
   `r̃ = rGenusTw` with `w = χ₋₄`), and `r(8n₁) = χ_{D₁}(2) r̃(n₁)` (class U, `w = χ₋₈`). This
   gives (Q1): `Y(cn₁, 32n₂) = 576·Σ_{S ⊆ odd} χ_{D₁}(−L)·r̃(n₁)·r̃(n₂)`. Then (Q3): for `p ∤ n₁`,
   the terms of `S` and `S ∪ {P}` agree (`p ∤ n₁n₂` and `χ_P(n₁) = χ_P(−L n₂)` from
   `n₁ + L n₂ = m·Do`), so the sum is `2^{|T'|}·genusTermTw L (n₁, n₂)`, `T'` the odd primes
   of `Do` not dividing `n₁`.
3. (Done: `glueCount_S`, `glueCount_U`, general form `glueCount_general`, `glueCount_of`.)
   *Gluing* (Q2, `GlueCount`):
   `fineCount N (cn₁) (32n₂)·2^{|T'|} = Y(cn₁, 32n₂)`. At `2` the gluing is automatic; at an odd
   `p | N` exactly one sign `ε` glues `(y₊, εy₋)` when `p ∤ n₁` and both glue when `p | n₁`
   (Lemma P / P', §11.3 step 4(i), proved on paper). Equidistribution of the sign over the
   pairs needs the sign-reversing map `Φ_p` of §11.3 step 4(ii); the per-pair glued counts are not
   constant in `β` (`n = 17, m = 1`: 24 or 48), so the equidistribution is a statement about the
   sum over `(α, β)`, not about one pair.

**Numerics.** `scripts/numerics/tunnell_classes_hurwitz.py 60 --pairs` asserts (Z), (B), (I),
(H), (T) as before and, for `n = 17, 33, 41, 57, 65, 105` (class S) and `m = 5, 13, 17, 21, 33`
(class U): (Q2) the gluing count, (QC) `Y = 288·Σ_{S ⊆ P(D)} χ_S(W)r_S r_S` with
`χ_P(W) = χ_P(−1)` at odd `P` (the Lean statement `pairCount_eq_genus` together with step 1),
(Q1) and (Q3).
