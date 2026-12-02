# Structures register: pivotal, novel and helpful observations

Started 2 Dec 2026 at the owner's request. Every observation that is pivotal, or just novel or
helpful, is recorded here as soon as it appears, whether or not it has been formalised yet.
Further down the line, especially at higher levels of abstraction, we may find that one of these
is exactly the structure we need to draw a parallel.

**What an entry records**
- **Status**, one of:
  - *Lean* (with names);
  - *exact* (an asserting script);
  - *certified* (ball arithmetic);
  - *by hand* (an argument not yet checked against the literature);
  - *numerical*;
  - *noted* (an idea only).
- **Classical link**: no novelty claims, but if a link of ours reached a classical result, the
  entry names that result.
- **Could parallel**: where else the same shape might appear. This is speculation, kept so that it
  can be checked later.

Older key facts live in `DICTIONARY.md` and the stage documents; section 2 indexes them.

## 1. Entries

### 1.1 The square of every Hecke character of a biquadratic field splits (2 Dec 2026)
- **Statement.**
  - Setting: `K/F` with group `V₄`, quadratic subfields `K₁, K₂, K₃`.
  - For every Hecke character `χ` of `K`:
    `χ² · (χ|_F ∘ N_{K/F}) = ∏ⱼ χ|_{Kⱼ} ∘ N_{K/Kⱼ}`.
  - Proof: one identity in the group ring, `2 + Σ_g g = Σⱼ (1 + σⱼ)`.
- **Status.** Lean for `ℚ(ζ₁₂)`, on ideals, for every completely multiplicative `χ`:
  `S71/SquareSplit.lean`, `sq_mul_restrQ_eq`.
- **Classical link.** The same relation in `ℤ[V₄]` gives Kuroda's
  `ζ_K ζ_F² = ζ_{K₁} ζ_{K₂} ζ_{K₃}` (Brauer relations).
- **Could parallel.**
  - Any place where a Klein four-group acts: the three readings of the trichord `{2,3,7}`
    (CS-GKS-TRIPLE §C3c).
  - The three involutions of `E_i × E_ρ`.
  - The Fock-space parity `(−1)^F` with two commuting gradings (S49, S53).

### 1.2 When a character of `ℚ(i)ℚ(ω)` is a Rankin–Selberg product (2 Dec 2026)
- **Statement.**
  - **Two subfields.** `χ = χ₁∘N₁ · χ₂∘N₂` (up to a power of the norm) if and only if
    `χ · χ^c` is a pullback `θ∘N_{K/ℚ}`.
  - **Three subfields.** `χ = ∏ χⱼ∘Nⱼ` if and only if every local component of `χ|_ℚ` is even.
    The obstruction is a vector of signs with product 1, coming from the kernel `C_ℚ[2]`.
- **Status.**
  - By hand: `S71-HECKE-OVER-K.md`, S71.3 items 2–3.
  - Lean has the two-subfield square form, `sq_mul_pow_eq`, and `ψψ^c = N³`
    (`psiHom_mul_gal11`).
- **Classical link.** Mackey's formula. `Ĥ⁻¹(G, C_K) = 0` for cyclic `G` (class field theory).
- **Could parallel.** "The split": theta sees the diagonal blocks, Hodge lives in the cross terms.
  This is the same dichotomy at the level of characters.

### 1.3 Every square sits inside a triple product (2 Dec 2026)
- **Statement.** In the three-subfield case,
  `L(f_{χ₁} ⊗ f_{χ₂} ⊗ f_{χ₃}, s) = L(χ, s) · L(χ^♯, s)`.
  - This is a Garrett triple product.
  - `f_{χ₃}` comes from the real quadratic field `ℚ(√3)`, so it is a weight-one form or a Maass
    form.
- **Status.** By hand (Mackey twice).
- **Classical link.** Garrett; Hecke and Maass (1949) for real quadratic fields.
- **Could parallel.** S62's Garrett pullback; Gross–Kudla–Schoen cycles, which live on triple
  products.

### 1.4 Some power of every character is a product of pullbacks, unless the group is "fixed-point-free" (2 Dec 2026)
- **Statement.**
  - Some power `χ^m` is a product of norm pullbacks from proper subfields if and only if no
    irreducible representation of `G` is fixed-point-free.
  - For abelian `G`, this means `G` is not cyclic.
  - For `(ℤ/2)^r`, the power is `m = 2^{r−1}`.
- **Status.** By hand; to be checked against the literature.
- **Classical link.** Artin's induction theorem and Brauer relations, read dually.
  Fixed-point-free representations: Wolf's classification.
- **Could parallel.**
  - Space forms: fixed-point-free groups are the fundamental groups of spherical space forms.
  - The orbifold points of the lattice.

### 1.5 Analytic rank of `P` is exactly 1 (2 Dec 2026)
- **Statement.** `Λ(P, 2) = 0` and `Λ′(P, 2) = 34.99385967511… > 0`, so
  `L′(P, 2) = 2.630185233583 ± 5·10⁻¹³`.
- **Status.**
  - `Λ(P, 2) = 0`: Lean, `completedRS_two_eq_zero`.
  - The derivative: certified,
    `scripts/numerics/zeta12_P_derivative_certified.py` (Arb; Mellin inversion is the named
    input).
- **Could parallel.** Every rank-one Hecke character in the `ℚ(ζ₁₂)` table: the script takes any
  `ψ` given in coordinates.

## 2. Index of earlier key facts

| Key fact | Date | Where |
|---|---|---|
| Four curves give everything: `E×0, 0×E, Δ, Γ_i` span Hodge on `E_i × E_i` | 25 Nov 2026 | S43 docs; `S51/ProductIntersection.lean` |
| The split: theta sees diagonal blocks, Hodge lives in cross terms | 25 Nov 2026 | `DICTIONARY.md` |
| Eta, eta quotients and Dedekind zeta form one ladder | 27 Nov 2026 | `S54-PROGRESS.md` |
| The central object: `L(H²(E_i × E_i)/ℚ(i))` by ideals | 29 Nov 2026 | `S62/IdealSum.lean` |
| Genus two is orthogonal: `Sp(4) ≅ Spin(3,2)`, Plücker null vectors | 29 Nov 2026 | S41 `SymplecticOrthogonal`, S42 `WeightTwoPlucker` |
| Derivations of the Dirichlet algebra: `D_log = −d/ds`, `D_{v_p} = θ` under Bell | 30 Nov 2026 | `DICTIONARY.md` §14 |
| Eta quotients form a graded monoid (exponents, orders, characters add) | 1 Dec 2026 | `ETA-MONOID.md`; `S69/EtaCharMul` |
| The palindrome: torsion from symmetry; the cycle is the non-palindromic Lévy area | 1 Dec 2026 | `CS-GKS-TRIPLE.md` §C3; `HarmonicPalindrome` |
| `ψ = Φ₁∘N₁ · Φ₂∘N₂`, so `L(P) = L(f₁ ⊗ η(2z)³η(6z)³)` | 1 Dec 2026 | S69, `PsiLSeries` |
