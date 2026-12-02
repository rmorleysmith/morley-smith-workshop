# S71: Hecke over `K`, the construction pushed to its general form

The owner's choice (2 Dec 2026), after the recap `docs/RECAP-2026-12-02.md`: push the S69
construction, its links and its implications as far as they go, by way of Hecke's own route, and
look for the observations that generalise.

## 0. Where things stand

**S69 gave one character.**
- The character is `ψ` of `K = ℚ(ζ₁₂) = ℚ(i)·ℚ(ω)`, with infinity type `(2, 0, 3, 1)` and
  conductor `𝔭₂²𝔭₃`.
- `L(ψ, s)` was proved in two readings. As an ideal sum it is `GL(1)` over `K`. As
  `L(f₁ ⊗ f₂, s)` it is `GL(2) × GL(2)` over `ℚ`.
- The functional equation, Tate's sign and the central zero `Λ(ψ, 2) = 0` are proved through the
  second reading only. That reading needs `ψ = Φ₁∘N₁ · Φ₂∘N₂`.

**TauCeti supplies the first reading** (tag `main-2026-12-01`, roadmap `LFunctions`, listing of
2 Dec 2026).
- **Characters.** Algebraic Hecke characters (`Grossencharacter K 𝔪`) as idele class characters
  with presentations, conductors, finite character, Gauss sums and harmonic polynomials.
- **Hecke's method.** Hecke's twisted theta series and its Mellin kernel. For the untwisted case
  they have the theta transformation with one parameter per place, the unit fundamental domain,
  and the completed Dedekind zeta function with its functional equation.
- **Interface.** An `L`-function data interface (`HasFunctionalEquation`, `rootNumber`).
- **Still to come.** The functional equation of a Grössencharacter `L`-function is roadmap Layer 6
  (§§6.9–6.10). It is not yet stated at the tag.
- **Missing direction.** TauCeti goes from an idele character to an ideal character
  (`HeckeCharacter.idealCharacter`). The converse is missing: from Hecke's classical data on
  ideals to an idele class character.

So the plan works on our own objects and the missing converse, and takes the general
functional equation from upstream when it lands. Our own route remains as the check.

## 1. Stages

**S71.0. The pin.** Bump TauCeti from `522d48f` (untagged) to the tag `main-2026-12-01`.
- The toolchain and the Mathlib commit are the same on both sides.
- Fix what breaks, merge, push. This also makes our pin a tagged one, which Palomar requires.

**S71.1. Hecke's data gives a Hecke character** (the missing converse).
- Input: a multiplicative function on the ideals prime to `𝔪` with
  `χ((a)) = χ_f(a) ∏_τ τ(a)^{−n_τ}` for `a` prime to `𝔪`, where `χ_f` is a character of
  `(𝓞/𝔪)ˣ`.
- Output: the unique idele class character inducing it, and its `Grossencharacter` presentation.
- Neukirch VII (6.13) states it. This is foundational; offer it upstream.

**S71.2. Our characters as TauCeti objects.**
- Instances: `ψ` itself, the CM characters of `E_i` and `E_ρ` over `ℚ(i)` and `ℚ(ω)`, and every
  power `ψ_i^j`, `ψ_ρ^l` and product in the S67/S68 table.
- Identify their `lFunctionC` with our ideal sums (`psiHom`, `IdealSum`, `IdealSumRho`).
- Identify their Gauss sums with ours (`RootNumberLocal`, `TateGlobal`).

**S71.3. The split as a theorem about characters** (the generalisation test).
- For a biquadratic CM field `K = K₁K₂` with `K₁`, `K₂` imaginary quadratic:
  - **(a) At infinity every algebraic Hecke character of `K` factors.** Index the four
    embeddings by pairs `(a, b)`. Complex conjugation is `(a, b) ↦ (ā, b̄)`, so purity gives
    `n₁₁ + n₂₂ = n₁₂ + n₂₁ = w`, and every such type is `m_a + m′_b`, a sum of a type from `K₁`
    and a type from `K₂`. (Checked by hand. To be proved in Lean, with the integrality of
    `m`, `m′`.)
  - **(b) The obstruction is finite.** The obstruction to `ψ = ψ₁∘N₁ · ψ₂∘N₂` is a finite-order
    character of `K` modulo norm pullbacks. Dually it lives in the kernel of the norm map
    `Cl_𝔪(K) → Cl_{𝔪₁}(K₁) × Cl_{𝔪₂}(K₂)`.
  - **(c) Mackey.** When it vanishes, `Ind_K^ℚ ψ = Ind_{K₁}^ℚ ψ₁ ⊗ Ind_{K₂}^ℚ ψ₂`, and
    `L(ψ, s) = L(f_{ψ₁} ⊗ f_{ψ₂}, s)`. S69 is the case `ψ`.
- Test: for every character in the `ℚ(ζ₁₂)` table and every Fermat-quotient Jacobi-sum
  character of `F₁₂`, `F₂₄`, `F₃₆`, decide whether the obstruction vanishes.
- Exact arithmetic first, then Lean for the infinity-type half and the finite cases.
- The classical content is Mackey's formula for induced representations and Hecke's theta
  series. What we are looking for is how far "every Hecke character of a biquadratic CM field
  is a Rankin–Selberg product" holds, and what measures the failure.

**S71.3, refined (2 Dec 2026, worked by hand; elementary, to be checked against the literature).**

*Notation.* `K = ℚ(ζ₁₂)`, `σ₁ = gal5` fixes `K₁ = ℚ(i)`, `σ₂ = gal7` fixes `K₂ = ℚ(ω)`, and
`σ₁σ₂ = gal11 = c` is complex conjugation. For an ideal function `χ` of `K`, write
`χ|_{Kⱼ}(𝔟) := χ(𝔟𝓞_K)`. Then `χ(𝔞)χ(σⱼ𝔞) = χ|_{Kⱼ}(N_{K/Kⱼ}𝔞)`, because
`𝔞·σⱼ𝔞 = (N_{K/Kⱼ}𝔞)𝓞_K`.

- **The square always splits.** Suppose `χχ^c = N^w`, i.e. `χ(c𝔞) = \overline{χ(𝔞)}` and
  `|χ(𝔞)|² = N𝔞^w`. This holds for Jacobi-sum characters and for our `ψ`. Then `σ₂ = σ₁c` gives
  `χ(σ₁𝔞)χ(σ₂𝔞) = N𝔞^w`, and so
  **`χ(𝔞)² = χ|_{K₁}(N₁𝔞) · χ|_{K₂}(N₂𝔞) · N𝔞^{−w}`**.
  - `χ²` is a product of pullbacks from `ℚ(i)` and `ℚ(ω)`, with explicit factors: the
    restrictions of `χ` to the two subfields.
  - So `L(χ², s)` is a Rankin–Selberg product for every such `χ`.
- **The obstruction for `χ` itself is 2-torsion.** It is the class of `χ` in
  `A / (A^{σ₁} · A^{σ₂})`, where `A` is the group of such characters, and the identity above shows
  it is killed by 2.
  - `σ`-invariant characters are norm pullbacks. For a cyclic `Gal(K/Kⱼ)` this uses
    `Ĥ⁻¹(G, C_K) = 0` from class field theory.
  - The condition `(1 − σ₁)(1 − σ₂)χ = 1` that one might expect as a test is just purity, so it is
    automatic.
- **What this changes.** The S69 route (Rankin–Selberg, finite unit groups only) reaches every
  `χ²` and every factoring `χ`. Hecke over `K` is needed only for the 2-torsion residue.

*Lean steps, on our own objects (no upstream functional equation needed):*
- (a) **Generic local Mackey identity.** For multiplicative `a` on the ideals of `ℤ[i]` and `b` on
  those of `ℤ[ω]`, and `p ≥ 5`:
  `∏_{𝔓 ∣ p}(1 − a(N₁𝔓)b(N₂𝔓)T^{f}) = ∏_{α, β}(1 − αβT)` over the Satake roots of `a` and `b`
  at `p`. This generalises `PsiPrimes.localIdentity` from `(Φ₁, Φ₂)` to every pair.
- (b) `normCoeff(a∘N₁ · b∘N₂) = ` the Rankin–Selberg convolution of the coefficients, at every
  `n` coprime to 6 (and at 2, 3 by the conductor). This generalises `normCoeff_psi_eq`.
- (c) The square identity on the ideals of `ℤ[ζ₁₂]`, and `L(χ²)` as a Rankin–Selberg product for
  every self-dual `χ`.
- (d) Test cases: the Jacobi-sum characters `J(a, b)` of `F₁₂`. Decide which `J` factor
  themselves, which is the 2-torsion class, by exact arithmetic.
- (e) Further generalisations, as questions for now:
  - `ℚ(ζ₈) = ℚ(i)ℚ(√−2)`, the other cyclotomic biquadratic CM field;
  - multiquadratic CM fields, e.g. `ℚ(ζ₂₄)` with group `(ℤ/2)³`: is `χ^{2^{r−1}}` always a
    product of pullbacks?

**S71.4. Hecke's twisted theta inversion for imaginary quadratic and biquadratic `K`.**
- Our `TwistTheta` (S69 stage 2) is the rank-2 lattice case with the linear harmonic factor
  `cz̄ + d`.
- Generalise it to harmonic factors `z^k` at each complex place and to lattices in `ℂ²`. Hecke's
  lemma: `z^k e^{−π|z|²}` is a Fourier eigenfunction with eigenvalue `(−i)^k`.
- Feed it to TauCeti's Mellin kernel. If upstream Layer 6 lands first, use it and keep ours as
  the check. Our route covers the two cases we need, upstream's covers all `K`.

**S71.5. Every row of the table.**
- With the functional equation for each `ψ_i^j ψ_ρ^l`, S68's closed formula for forced zeros
  becomes Lean theorems `Λ = 0` at the centre, in every odd degree of `E_i^a × E_ρ^b`. At present
  it only counts signs.

**S71.6. The BSD families** (`BSD-ALL-GENERA` §5, option D).
- The congruent-number curves `y² = x³ − n²x` are `L(ψ_i ⊗ χ_n)` over `ℚ(i)`. The cube-sum curves
  `x³ + y³ = n` are `L(ψ_ρ ⊗ ·)` over `ℚ(ω)`.
- One functional equation and Tate's local constants give the root number uniformly in `n`.
- Target: `n ≡ 5, 6, 7 (mod 8) ⇒ Λ(E_n, 1) = 0`. This is the classical sign computation behind
  the conjecture that such `n` are congruent numbers.
- Then the cube-sum analogue: Sylvester's primes, `p ≡ 4, 7, 8 (mod 9)`.

**S71.7. The `L`-function data interface.**
- Register `L(P, s)` and the table's `L`-functions in TauCeti's interface
  (`HasFunctionalEquation`).
- Their general lemmas then apply: order at the centre from the sign, log-derivatives, and the
  explicit formula, which is the home of `WEIL-POSITIVITY-NOTES`.

## 2. What would count as pivotal

- **S71.3.** A clean criterion, in Lean, for when a Hecke `L`-function of a biquadratic CM field
  is a Rankin–Selberg product, with the obstruction named as a class group. That is the split
  (the corpus's key fact) as a theorem about characters.
- **S71.5 and S71.6.** Forced central zeros proved uniformly over infinite families (the table
  in every degree, and the congruent-number and cube-sum twists) rather than one motive at a
  time.
- **The comparison of two proofs.** For `ψ`, two independent proofs of the same functional
  equation: Hecke over `K`, and Rankin–Selberg over `ℚ`. That is the formal instance of a
  transfer of functional equations along automorphic induction.

## 3. What stays classical, and what is ours

- **Classical:** Hecke (1918–20), Weil (1952) for Jacobi sums, Tate (1950), Mackey, Rankin–Selberg
  and Shimura, Tunnell (1983), and the root numbers of the congruent-number and cube-sum families.
- **Ours:** the explicit objects; the obstruction computation for the table and the Fermat
  quotients; the uniform Lean statements; the two-route comparison.
