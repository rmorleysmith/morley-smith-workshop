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
  - `Λ(ψ, 2) = 0`: Lean, `completedRS_two_eq_zero`. `L(P) = L(ψ)` is Weil's theorem (1952), a named input
    (checked at twelve split primes in `JacobiHecke`). Corrected 4 Dec 2026 (`REVIEW-2026-12-04` §3.3).
  - The derivative: certified,
    `scripts/numerics/zeta12_P_derivative_certified.py` (Arb; Mellin inversion is the named
    input).
- **Also for `M`.** `L′(M, 2) = 5.68566690522 ± 2·10⁻¹²` is certified with the same script (mode
  `M`, conductor `864²`). Its functional equation is a named input.
- **Could parallel.** Every rank-one Hecke character in the `ℚ(ζ₁₂)` table: the script takes any
  `ψ` given in coordinates.

### 1.6 The Gross–Schoen height of `C₁₂` is the height of `P` alone (2 Dec 2026)
- **Statement.**
  - The base point over `x = 0` is `μ₁₂`-fixed, and `H¹(C₁₂)` has no `μ₁₂`-invariants. So
    `x_e = e − K/(2g−2)` is torsion.
  - In Zhang's formula,
    `⟨Δ_e, Δ_e⟩ = (3/2)ω_a² − Σ_v φ(X_v) log Nv`.
  - This is the height of the `P`-component, with nothing projected away.
- **Status.** By hand, from S.-W. Zhang, Invent. Math. 179 (2010), Thm 1.3.1.
- **Could parallel.** Any curve with a large cyclic automorphism group and a fixed point. The
  symmetry that isolates `P` in cohomology also isolates it in the height.

### 1.7 The third subfield `ℚ(√3)` reappears as the trace field of `C₁₂`'s triangle group (2 Dec 2026)
- **Statement.**
  - `C₁₂` is uniformised by the triangle group `(4, 6, 12)`.
  - That group is not arithmetic: its arithmetic dimension is 2 and its invariant trace field is
    `ℚ(√3)`.
  - `ℚ(√3)` is the third quadratic subfield of `ℚ(ζ₁₂)`. It is the field whose characters give the
    weight-one or Maass factor in 1.3.
- **Status.** Arithmetic dimension: read, Nugent–Voight arXiv:1510.04637. The link to S71 is
  noted.
- **Could parallel.** A modular embedding of `C₁₂` into a Hilbert or quaternionic modular surface
  over `ℚ(√3)` (Cohen–Wolfart). The triple-product factor `f_{χ₃}`.

### 1.8 The S71 factorised shape is the input of a 2026 Euler system over `ℚ(ζ₁₂)` (2 Dec 2026)
- **Statement.**
  - Do (arXiv:2610.28196) builds anticyclotomic Euler systems for characters of a biquadratic
    `K₁K₂`.
  - Those characters have the shape `ψ₁ · ψ̃₁′^c · ψ̃₂ · N^{…}`: products of pullbacks.
  - His worked example is `ℚ(ζ₁₂)`.
  - Our `M` and `P` look like his "unconjugated" side, which is constructed there but not applied.
- **Status.** Matched up to PDF checks: `CS-DO-MATCHING.md` (PARI and exact). `M` is the
  unconjugated side; `P` is the conjugated side of a twisted balanced triple (1.10).
- **Could parallel.** Bloch–Kato upper bounds for every factorising row of the `ℚ(ζ₁₂)` table.

### 1.9 The split picks the geometric presentation (2 Dec 2026)
- **Statement.** `L(P)` has two Rankin–Selberg readings.
  - `(f₁, ℚ(ω), Φ₂)` has `ε_∞ = +1`, so the sign sits at a finite place and there is no
    Heegner-type cycle.
  - `(f₂, ℚ(i), Φ₁N)` has sign set `{∞}`, so the coherent algebra is `M₂(ℚ)` and generalized
    Heegner cycles exist.
  - The two quadratic subfields play different geometric roles for the same `L`-function.
- **Status.** By hand (Saito–Tunnell at 2 and 3; unverified).
- **Could parallel.** A second cycle for `P`. In rank 1, its AJ point should be proportional to the
  GKS point.

### 1.10 Ring class twists move a triple's sign without moving the motive (2 Dec 2026)
- **Statement.**
  - Write a character as a conjugated side, `χ = ψ₁ψ₁′^c · ψ₂` (pullbacks to `K₁K₂`).
  - For a ring class character `λ` of `K₁` (`λ|_ℚ = 1`), the substitution `(ψ₁′, ψ₁) ↦ (ψ₁′λ, ψ₁λ)`
    fixes `χ` and every nebentypus. It multiplies the partner `ψ = ψ₁ψ₁′ψ₂` by `λ²`.
  - The triple's root number is `ε(χ)ε(ψλ²)`. So the twist moves the sign between the finite places
    and `∞` while the motive `χ` stays put.
  - For `P`, conductor-8 `λ` does this, and odd conductors never do. The winning triple is
    `(y² = x³ + 2x, θ_{νψ̄_E²λ}, η(2z)³η(6z)³)`, weights `(2, 3, 3)`, with sign set `{∞}`.
  - Also: `Φ₁/ψ̄_E = ν` has finite order (in `μ₈`, `ν|_ℤ = χ₁₂`). So the S69 character `Φ₁` is
    "`32a2` twisted by a weight-one dihedral character".
- **Status.** PARI and exact: `scripts/numerics/zeta12_do_matching.py`; `CS-DO-MATCHING.md`.
- **Classical link.**
  - The choice of an auxiliary imaginary quadratic field satisfying the Heegner hypothesis in
    Gross–Zagier, where `L(E/K) = L(E)L(Eᴷ)` and `L(Eᴷ, 1) ≠ 0` is the partner.
  - Here the partner `L(ψλ², centre) ≠ 0` plays `L(Eᴷ, 1)`'s role.
  - Prasad's dichotomy decides which quaternion algebra carries the cycle.
- **Could parallel.**
  - Every row of the `ℚ(ζ₁₂)` table with a factorisation (1.2): search `λ` until the sign set is
    `{∞}`.
  - The anticyclotomic `λ`-family is the variable of Do's Euler system itself: the twist that fixes
    the sign is a point of the family that the Euler system interpolates.

### 1.11 The twist `λ` is Gauss's biquadratic character of 2, a choice among lattices (2 Dec 2026)
- **Statement.**
  - The conductor-8 ring class character `λ` of `ℚ(i)` satisfies `λ(π) = conj (2/π)₄`, and
    `λ(π) = 1` exactly when `p = x² + 64y²`.
  - So `32a2 ⊗ λ` (the curve `y² = x³ + 2x`, conductor 256) is the CM theta series re-weighted by
    `μ₄` over the four binary forms of discriminant `−256`.
  - Twisting a triple product by a ring class character is a weighting inside the monoid
    (lattices, `⊕`) → (theta series, `×`).
- **Status.** Exact, at all 211 primes `p ≡ 1 (4)` below 3000: `zeta12_do_matching.py`.
- **Classical link.** Gauss's criterion for 2 to be a biquadratic residue (1828); the quartic twists
  `y² = x³ + Dx`.
- **Could parallel.**
  - Böcherer's sums `Σ_{T ∈ Cl_K} Λ(T) a(T)` for Siegel forms (`SIEGEL-TRIPLE-TWISTS.md` §3).
  - The lattice-point path (S56): Gauss's forms as the dial.

### 1.12 The χ-branch sign alternates with the weight mod 4, and the Hida family picks `+1` (2 Dec 2026)
- **Statement.**
  - Along the g-family of `T_λ`, the χ-member `(νψ̄_E^{k₁−2})~Φ̃₂` has sign `−1` for `k₁ ≡ 1 (4)`.
  - It has sign `+1`, with `L ≠ 0`, for `k₁ ≡ 3 (4)` and `k₁ ≥ 7`. At `k₁ = 3` (`P`, balanced) the
    sign is `−1`.
  - Since `4 | p − 1` for `p ≡ 1 (12)`, every classical unbalanced point of the family through
    `P` has sign `+1`. That is Do's condition (4), so his Theorem 6.8.1 lower bound applies, modulo
    Lemma 6.6.2.
- **Status.** PARI, at `k₁ = 5, 7, 9, 11, 15` (and 17 in scratch): `zeta12_do_matching.py`;
  `CS-DO-MATCHING.md` §4.
- **Classical link.** Root numbers of `ψ^k` for a CM character: the archimedean factor `i^{k−1}`
  (Rohrlich-type sign alternation).
- **Could parallel.** The parity `(−1)^F` (S49, S53): the sign is a weight parity, and the balanced
  point is where it flips relative to the family.

### 1.13 One formula, two completions: `P`'s Jacobi sums are beta values at ∞ and `Γ_p`-quotients at `p` (2 Dec 2026)
- **Statement.**
  - `P`'s Frobenius at `𝔭 | p`, `p ≡ 1 (12)`, is `α₁α₂α₉` with `α_u = −J(χ^u, χ^{2u})`.
  - At the complex place, the matching periods are the beta integrals
    `B(u/12, 2u/12) = Γ(u/12)Γ(2u/12)/Γ(3u/12)` on `y¹² = x(1−x)²`.
  - At `p`, embed `ζ ↦ Teich(r)`. Then each `α_u = (−p)^e Γ_p(f₁)Γ_p(f₂)/Γ_p(f₃)`, with
    `f_i = {−iu/12}`, `e = f₁ + f₂ − f₃ ∈ {0, 1}`, and `Γ_p` Morita's `p`-adic Gamma.
  - The four conjugates have valuations `(2, 0, 3, 1)`, equal to the infinity type. So Newton = Hodge,
    and `P` is ordinary at every `p ≡ 1 (12)`.
  - The unit root is `u_p(P) = ∏_{u ∈ {5, 10, 9}} Γ_p({−u/12})Γ_p({−2u/12})/Γ_p({−3u/12})`.
- **Status.** Asserted exactly mod `p⁸` at `p = 13, 37, 61, 73, 97, 109`:
  `scripts/numerics/zeta12_P_gross_koblitz.py` (b950066).
- **Classical link.**
  - Stickelberger (1890) gives the slopes.
  - Gross–Koblitz (1979) gives the `Γ_p` formula.
  - The parallel between `B(a, b)` at `∞` and `Γ_p`-quotients at `p` is Coleman's and Ogus's
    `p`-adic Chowla–Selberg picture `[rec]`.
  - **Link of ours:** the same `(u, 2u, 3u)` triples feed S68's harmonic volume
    `R = ₃F₂/(B·B)`.
- **Could parallel.**
  - The unit root is the `p`-adic period of `P`. Do's `p`-adic `L`-function is normalised by
    `Ω_p/Ω_∞` (his (6.27)). So this is the `p`-adic factor of the non-torsion test in
    `CS-DO-MATCHING.md` §4.

### 1.14 The balanced point is congruent to `l = p + 2`, where two small rationals decide non-torsion (2 Dec 2026)
- **Statement.**
  - Do's factorisation writes `(𝓛_p^g)²` for `T_λ` as `w ·` (Katz `ψ`-branch) `·` (Katz `χ`-branch).
  - Each branch is integral in the weight variable, so its value at `l = 3` (`P`, balanced, outside
    the range) is `≡` its value at `l = p + 2` (inside the range) mod `p`.
  - At `p = 13`, normalised by the CM period of the dominant form's adjoint, the branch values are
    `N_χ(15) = 1/2835` and `N_ψ(15) = 289/430080`. Both are 13-adic units.
  - The Γ-factors are units, and no Euler factor at 13 is exceptional.
  - At `l = 27`, both `N`'s gain exactly one 13 in the denominator, cancelled by `Γ(14)`, resp.
    `Γ(15)`. The step ratio is `≡ 10 (mod 13)` on both branches.
- **Status.** PARI at 150 digits (fits to `10⁻¹²⁰`) plus exact Euler data:
  `scripts/numerics/zeta12_padic_branches.py`; `CS-PADIC.md`.
  - The conclusion `dim Sel_BK(P) = 1` rests on the items in `CS-PADIC` §5: Lemma 6.6.2(i), and the
    2,3-local constant being a 13-unit.
- **Classical link.**
  - Kummer congruences for Katz's measure; Shimura's Rankin–Selberg algebraicity; Damerell; Hida's
    adjoint formula.
  - **Link of ours:** the large primes of the Rankin–Selberg ratios cancel exactly against those of
    the adjoint chain.
- **Could parallel.**
  - Bertolini–Darmon–Prasanna: the out-of-range `χ`-value at `l = 3` as a `p`-adic Abel–Jacobi image
    of a cycle. That would be a `p`-adic twin of `C₁₂`'s Gross–Kudla–Schoen point.

### 1.15 Branch values are squares up to `l`-smooth factors (2 Dec 2026)
- **Statement.** The normalised Katz-branch values `N_χ(l)` and `N_ψ(l)` of `T_λ`, for
  `l = 7, 11, …, 31`, all have the form (an `l`-smooth rational) × (a square integer). Examples are
  `70793²` and `947²·121787²`.
- **Status.** PARI at 150 digits, rational fits to `10⁻¹²⁰`. `CS-PADIC.md` §3.
- **Classical link.** Waldspurger's formula: central values are squares of toric periods.
  Tunnell's congruent-number theorem is the classical instance.
- **Could parallel.** The square roots would be `p`-adically interpolable, giving a "square-root
  `p`-adic `L`-function" in the style of Bertolini–Darmon. Compare the `C₁₂` cycle, whose height is
  also a square-root object (S68).

### 1.16 The square roots are CM-point sums of `η(2z)³η(6z)³` over `Pic(ℤ[6i])` (2 Dec 2026)
- **Statement.** `L(χ_l, ½) = c_l π^{l−1} |S(l)|²`, where `S(l)` is the `φ`-weighted sum of
  `δ^{(l−5)/2}(η(2z)³η(6z)³)` over the four Γ₁(12) CM points of conductor 6. Here `c_l` is
  `l`-smooth. `S(l) = 0` exactly at sign `−1`. `|S(l)|²·(π/ϖ)^{2l−4}·κ⁻¹` is `5·2^a3^b·A(l)²`, with
  `A(l)` = 1, 1, 1, 7, 187, 11, 39937, … (`l = 7, 11, …`).
- **Status.** Numerical, asserted at 90 digits; `c_l` asserted at `l = 7, 15`.
  `scripts/numerics/zeta12_cm_square_roots.py`, `CS-PADIC.md` §8a.
- **Classical link.** Waldspurger; Bertolini–Darmon–Prasanna (toric periods of `δ^j f` at CM
  points); Rodriguez-Villegas–Zagier (integer square roots of central values).
- **Could parallel.** An exact Ramanujan-system recursion for `A(l)` (the rationals side), and
  `p`-adic interpolation of `S(l)` in `l` (the square root of §1.14's branch).

### 1.17 Square frame count: SL₂(ℤ) around `i` counted by two Eisenstein coefficients (2 Dec 2026)
- **Statement.** `#{γ ∈ SL₂(ℤ) : (a−d)² + (b+c)² = n}` is `16·(1⋆χ₋₄)(n)·(1⋆χ₋₄)(n+4)` for even
  `n ≥ 2`, half that for `n ≡ 1 (mod 4)`, and 0 for `n ≡ 3 (mod 4)`. The map
  `(a, b, c, d) ↦ (a−d, b+c, a+d, b−c)` is a bijection onto pairs of representations of `n` and
  `n + 4` with matched parities. Since `a²+b²+c²+d² = n + 2 = 2 cosh d(i, γi)`, this sorts the
  hyperbolic lattice count around `i` by distance.
- **Status.** Lean, `TauTrack/Hub/FrameCount.lean` (`card_framesSL`); standard axioms. It extends
  the public `SquareFrameEnergies.exists_iff`, which is the existence statement only.
- **Classical link.** Jacobi's two-square theorem (`S54.Lattice.card_two_squares`). Hyperbolic
  lattice-point counting (Selberg, Patterson). Shifted convolution sums `Σ r₂(n) r₂(n+h)` of the
  weight-one Eisenstein series of `ℚ(i)`.
- **Could parallel.** On the spectral side the weights are `|u_j(i)|²`, toric periods of Maass forms
  at the CM point `i`. These are the trivial-character, maximal-order relatives of §1.16. The
  divisor-sum (σ-type) side and the period side are the two ends of the same expansion.

### 1.18 The square roots are coefficients on a line in a quartic field (2 Dec 2026)
- **Statement.**
  - On `X₀(12)`, take `θ₁ = η(2z)η(12z)⁶/(η(4z)²η(6z)³)` and the Hauptmodul
    `t = η(4z)⁴η(6z)²/(η(2z)²η(12z)⁴)`. Then `D t = −η(2z)³η(6z)³/θ₁`.
  - At the four CM points of §1.16, `t⁴ − 6t² − 24t − 3 = 0`, and the period factor `u` has `u² = 1/(16t)`.
  - The sum becomes `Π(X_l)` with `X_l ∈ ℚ(t)` built by a polynomial recursion over `ℚ`. `X_l` lies on
    `ℚ(t² + 2t − 3)` or `ℚ(t² − 6t − 3)` according to `l mod 4`, and `Π(t² − 6t − 3) = 0`.
  - So `√L(χ_l, ½)` is the rational number `κ_l`, up to the period `π^{(l−1)/2}(ϖ/π)^{l−2}`, a fixed
    constant and an `l`-smooth factor.
- **Status.**
  - Exact over `ℚ` for `l ≤ 231`; the CM-orbit identities numerically at 400 digits.
  - `scripts/numerics/zeta12_cm_exact.py`; `CS-PADIC.md` §8b.
  - The line for all `l` is open. The expected route is the Atkin–Lehner `W₄: t ↦ (3−t)/(1+t)`, the only
    Möbius map preserving the orbit.
- **Classical link.** Rodriguez-Villegas–Zagier: the differential equation of a Hauptmodul gives
  Taylor coefficients at CM points. Zagier's modified derivatives. Shimura reciprocity.
- **Could parallel.**
  - A Lean proof of the recursion and of the line for each fixed `l`.
  - Kummer-type congruences of `κ_l` at `p = 13` (no `A(l)` up to 231 is divisible by 13), as a
    hands-on `p`-adic `L`-function on the rationals side.

### 1.19 The frame count is the Bergman kernel at `i`: frames → Eisenstein × CM → central values (2 Dec 2026)
- **Statement.**
  - Under the Cayley transform the frame coordinates of `γ ∈ SL₂(ℤ)` are `2β̄` and `2α`.
  - `Σ_γ ᾱ^{−k}` is the shifted convolution of `θ²` (σ-type) against the CM form
    `θ_k = ¼Σ α^k q^{Nα}`.
  - It equals `(8π/(k−1)) Σ_f |f(i)|²/⟨f,f⟩`.
  - `f(i) ∈ ℚ·(ϖ/π)^k`, and `L(f × θ_k, k) = 2^{2k−2}π^{k+1}|f(i)|²/(k−1)!`.
  - Both sides vanish for `k ≡ 2 (4)`.
- **Status.**
  - Lean: the count, the even-energy weighted sum and the vanishing of moments
    (`Hub/FrameCount.lean`).
  - Numerical at `k = 12, 16, 20`: the kernel identity, the Chowla–Selberg values and the central-value
    formula (`scripts/numerics/frame_bergman_at_i.py`).
  - Write-up: `CS-FRAMES.md`.
- **Classical link.** Petersson's kernel; Zagier 1977; Chowla–Selberg; BDP.
- **Could parallel.** The same chain at conductor 6 is CS-PADIC §8a–8b. The Maass version with
  `|u_j(i)|²` is a third case of the sign pattern.

### 1.20 `SL₂(ℤ)` as Gaussian pairs, and the level-12 Hauptmodul as a σ-series (2 Dec 2026)
- **Statement.**
  - `γ ↦ (A, B) = (2α, 2β)` is a group-law-preserving bijection from `SL₂(ℤ)` onto
    `{(A, B) ∈ ℤ[i]² : N(A) − N(B) = 4, A ≡ B̄ mod 2}`.
  - The frame energy is `N(B) = 2 cosh d(i, γi) − 2`.
  - Separately, `D log t = −φ(−q²)²φ(−q⁶)²` for the `X₀(12)` Hauptmodul `t`. Its σ-expansion is
    Liouville's formula for `x² + y² + 3z² + 3w²`.
- **Status.**
  - Lean: `Hub/CayleyFrame.lean` (bijection, product law, inverse, stabiliser, cosh) and
    `Hub/FrameCount.lean` (`frame_moment_one_mod_four`).
  - The `t` identity is asserted to `q^400` (`scripts/numerics/hauptmodul12_sigma.py`); it is not in Lean.
  - Write-up: `CS-FRAMES.md` §2 and §7.
- **Classical link.** The Cayley transform and `SU(1, 1)`; Liouville's eight-term formulas for quaternary
  forms; Fine's theta identities.
- **Could parallel.** The level-3 analogue `θ log(c³/b³) = a²` (S56 CubicSystem) is already in Lean. The
  same Cayley coordinates over `ℤ[ρ]` would give the hexagonal frame at `ρ`.

### 1.21 The hexagonal frame at `ρ`, and Liouville's formula through `ℤ[ρ]/2` (2 Dec 2026)
- **Statement.**
  - At `ρ` the Cayley coordinates times `√−3` lie in `ℤ[ρ]`, with `N(A) − N(B) = 3`. The frame count is
    `36/18/0·(1⋆χ₋₃)(n)(1⋆χ₋₃)(n + 3)`.
  - The moments vanish unless `6 ∣ k`, and `cosh d(ρ, γρ) = 1 + 2n/3`.
  - The Bergman kernel at `ρ` has the same constant as at `i`. The central values over `ℚ(√−3)` are
    `2^{2k+1}π^{k+1}y₀^k|f(ρ)|²/(3^{5/2}(k − 1)!)`.
  - Separately, `3φ(q)φ(q³) = a(q) + 2a(q⁴)` by `ρ` cycling `𝔽₄ˣ`. This is the weight-one half of
    Liouville's formula for `x² + y² + 3z² + 3w²`.
- **Status.**
  - Lean: `Hub/HexCayley.lean`, `Hub/HexFrameCount.lean`, `Hub/HexSublattice.lean`.
  - Lean (later, 99e9010): the whole of Liouville's formula, `Hub/LiouvilleTwelve.lean`
    (`three_mul_ncard_Q`: classes in `𝔽₄²` plus the norm-doubling similitude `(u, v) ↦ (u + v, u − v)`) and
    `Hub/LiouvilleSigma.lean` (`liouville_twelve`, via S56 `thetaHex_sq`). (IIa), (IIb) were bypassed.
  - Asserted: the spectral side (`scripts/numerics/frame_bergman_at_rho.py`).
  - Write-up: `CS-FRAMES.md` §8–§10.
- **Classical link.** The Cayley transform at a CM point; Chowla–Selberg; Waldspurger and BDP;
  Liouville; the Borweins' cubic theta functions.
- **Could parallel.** Every class-number-one discriminant. With class groups, CS-PADIC §8. The genus-2
  frame at `iI₂` (CS-FRAMES §9).

### 1.22 `Sp(2g, ℤ)` as Gaussian matrix pairs; the energy matrix as Cartan projection (2 Dec 2026)
- **Statement.**
  - `M ↦ (P̃, Q̃) = ((A + D) + i(B − C), (A − D) − i(B + C))` is a bijection from `Sp(2g, ℤ)` onto
    `{P̃P̃ᴴ − Q̃Q̃ᴴ = 4, P̃Q̃ᵀ = Q̃P̃ᵀ, P̃ ≡ Q̄̃ mod 2}`, with a group law.
  - `tr(Q̃Q̃ᴴ) = ‖M‖² − 2g`.
  - On `SL₂(ℤ)^g`, `E = Q̃Q̃ᴴ` is diagonal.
  - (Asserted, exact) `charpoly(MMᵀ)(x) = x^g·charpoly(E)(x + 1/x − 2)`: `E` is the Cartan projection
    of `M`.
  - The stabiliser of `iI₂` has order 32 (`μ₄ ≀ S₂`).
- **Status.**
  - Lean: `Hub/SiegelCayley.lean` (3630fb6).
  - Asserted: `scripts/numerics/siegel_frame_genus2.py` (brute force over `Sp(4, ℤ)` to trace 6, and the
    Cartan identity).
  - Write-up: CS-FRAMES §11.
- **Classical link.** The Cayley transform of Siegel's half space onto the generalised disc; the
  Cartan (`KAK`) decomposition; `Aut(E_i × E_i)`; Hermitian modular forms over `ℚ(i)` (Braun, Krieg).
- **Could parallel.**
  - Done 2 Dec night, CS-FRAMES §11.3:
    - S62's `x` (`det G = (d − a) − i(b + c)`, `x = Im(Ḡ₀₀G₁₀)`, independent of `E₀₁`);
    - multiplier `m`;
    - the `ρ` version (`HexSiegel`);
    - Gram/Cartan as theorems;
    - stabiliser = 32.
  - Open: `N(E)` through S65's local densities.

### 1.23 Liouville's step is the prime `1 + i` of `ℤ[ζ₁₂]` (2 Dec 2026, night)
- **Statement.**
  - `ℤ[ρ]² = ℤ[ζ₁₂]` as a `ℤ[i]`-module, with `N((a + bi)p) = (a² + b²)N(p)`.
  - The ideal `(1 + i)` is the isotropic line `{z₁ ≡ z₂ mod 2}`, and `(1 + i)² = (2)`.
  - Liouville's lattice identity reads `3·#Q(n) = #T(n) − 2·#(𝔭 ∩ T(n)) + 4·#(𝔭² ∩ T(n))`.
  - In genus-one Cayley terms, Liouville's map is the multiplier-2, energy-0 frame `P̃ = 2(1 − i)`.
- **Status.** Lean: `Hub/LiouvilleZeta12.lean`, `SiegelLinks.liouville_frame` (90e7b76, a898c73).
- **Classical link.** `2 = −i(1 + i)²` ramifies in `ℚ(i)` and is inert in `ℚ(√−3)`, so in `ℚ(ζ₁₂)`,
  `2 = 𝔭²` with residue degree 2. It is the unique prime above 2 of `ℤ[ζ₁₂]`, the ring over whose ideals S69 writes `L(ψ)`.
- **Could parallel.**
  - The other quaternary forms of level 12 (`x² + 3y² + 3z² + 9w²`, …) through the primes above 3.
  - Hecke operators at inert primes for `U(2)` over `ℚ(√−3)`.

### 1.24 The genus-2 count is a symmetric square root of `E(E + 4)` (2 Dec 2026, late)
- **Statement.**
  - For `M ∈ Sp(2g, ℤ)` put `𝒱 = P̃Q̃ᵀ`. Then `𝒱` is symmetric, `𝒱𝒱ᴴ = E(E + 4)`, `E𝒱 = 𝒱Ē`, and
    `𝒱 ≡ Ē (mod 2)`.
  - `(E + 2, 𝒱)` is the Cayley frame of the Gram matrix `S = MMᵀ`, i.e. of the point `M(iI_g)`.
  - Each fibre of `M ↦ (E, 𝒱)` is a coset of `U_g(ℤ[i])`, which has 32 elements in genus two.
  - So `N(E) = 32·#Sym(E)`, where `Sym(E)` is the set of symmetric Gaussian `𝒱` with the three
    properties. Genus one: `#{γ : N(B) = n} = 4·#{v : |v|² = n(n + 4), v ≡ n (2)}`.
- **Status.**
  - Lean: `Hub/SiegelCount.lean`, all statements except `Sym(E) ⊆ image`.
  - That inclusion uses the classical fact that positive unimodular forms of rank 4 are sums of four
    squares; the equality is asserted for `tr E ≤ 11` (`scripts/numerics/siegel_count_genus2.py`).
- **Classical link.**
  - `E ∈ Herm₂(ℤ[i]) = NS(E_i × E_i)`, with `tr E = E·θ` and `2 det E = E²` (Néron–Severi of a CM
    square).
  - The genus-one form is the hyperbolic lattice-point count at `i` as a representation number.
- **Could parallel.**
  - For distinct eigenvalues, a relative norm equation in `ℚ(√D, i)` summed over ideal classes of
    `ℤ[i][E]`: the Hilbert-modular (real multiplication) side. Matched in class-number-one cases only.
  - Scalar `E`: Siegel/Hermitian local densities (S65).
  - The hexagonal frame at `ρI_g` (`HexSiegel`) should give the same with `ℤ[√−3]` and `E(E + 12)`.

### 1.25 Genus-two counts at `iI₂` are ideal counts in `ℚ(√D, i)` (2 Dec 2026, night)
- **Statement.**
  - For `E` with irrational eigenvalue `e ∈ F = ℚ(√D)` and `K = F(i)`:
    `N(E)/32 = ½|μ_K|·#{𝔫 ⊂ O_K : 𝔫·c(𝔫) = (e(e + 4)), 𝔫 ∈ [𝔟_E]⁻¹}`, with
    `𝔟_E = 𝔞/c(𝔞)` for the ideal `𝔞` that `ℤ[i]²` becomes under `E`.
  - The number of `E` with a given spectrum is `8·h(K)/h(F)`.
- **Status.**
  - The bijection `𝒱 ↔ w ∈ 𝔟_E` with `N_{K/F}(w) = e(e + 4)` is argued in CS-FRAMES §11.5.
  - Asserted: the identity for 344 energies (`tr ≤ 11`), and the count of `E` for 2122 spectra, both
    for `D ≡ 1 (4)` squarefree (`scripts/numerics/siegel_count_norms.py`).
  - The parity halving is observed only. `D` even, non-squarefree `D` and square `D` are open.
- **Classical link.**
  - Latimer–MacDuffee (matrices with given characteristic polynomial ↔ ideal classes).
  - CM theta series of `K/F` and Hilbert modular forms of weight one.
  - The relative class number `h⁻(K)`.
  - Genus one is `r₂(n(n + 4))`, the theta series of `ℤ[i]`.
- **Could parallel.**
  - The hexagonal frame at `ρI₂` with `ℚ(√D, √−3)` and `e(e + 12)`.
  - `ℚ(√3)` gives `K = ℚ(ζ₁₂)`, the S67/S69 field (CS-FRAMES §11.6, asserted).
    - The energies with spectral field `ℚ(√3)` count generators of ideals of `ℤ[ζ₁₂]` of relative
      norm `e(e + 4)`. The weight at `𝔭 = (1 + i)` is fixed by `v₂(det E)` (1.26).
    - Ideals prime to `𝔭` never contribute, so `D = 12` itself is empty.
    - `𝔭` is the prime of Liouville's step (1.23).

### 1.26 The parity condition is `𝒱 ≡ E (mod 2)`, and at 2 it carries no character (2–3 Dec 2026)
- **Statement.**
  - For every `M ∈ Sp(2g, ℤ)`, `𝒱 ≡ E (mod 2)`. If `E = 2E'`, then `𝒱 = 2𝒱'` with
    `𝒱'𝒱'ᴴ = E'(E' + 2)`.
  - In genus two, with `E = (a b; b̄ c)`, a parity-compatible frame needs `c·Im b ∈ (b, b̄, c − a)`.
  - When this criterion holds and the conductor of `ℤ[i][e]` is a power of 2:
    `N(E) = 32·w(E)·#{𝔫 : 𝔫c(𝔫) = (m), 𝔫𝔟_E has an exact-norm generator}`. The weight `w(E)` is
    the stabiliser of the parity coset in `μ_K`, and `4 | w(E)` exactly when `E ≡ 0 (mod 1 + i)`.
  - Over `ℚ(ζ₁₂)`: `N(E) > 0` forces `v₂(det E)` even and at least 2. The criterion fails exactly
    when `v₂(det E) = 0`.
- **Status.**
  - Lean: `Vt_sub_energy`, `Vt_halve`, `parity_criterion_two` (`Hub/SiegelCount.lean`).
  - Proved by an exhaustive search mod 8: the case `v₂(det E) = 0`.
  - The rest is asserted for `ℚ(ζ₈)`, `ℚ(ζ₁₂)` and `D ≡ 1 (4)` squarefree
    (`scripts/numerics/siegel_count_two_adic.py`, CS-FRAMES §11.7–11.8).
- **Classical link.**
  - Genus one: `v ≡ n (mod 2)` in `#{γ : N(B) = n} = 4·#{v : |v|² = n(n + 4), v ≡ n (2)}`.
  - Anticyclotomic (ring class) characters of CM extensions.
  - Gauss and Dedekind on orders and conductors.
- **Could parallel.**
  - At odd `p | f/2`, the weights vary between ideals: ring class characters of `ℤ[i][e]`, whose
    theta series are CM forms of `K/F`.
  - At 2, `μ_K` absorbs the anticyclotomic group in every family tested.

### 1.27 Frame counts at the centre are Dedekind-zeta coefficients (3 Dec 2026)
- **Statement.**
  - Genus one: `#{γ ∈ SL₂(ℤ) : Σ γ_{kl}² = n + 2}` is `8·(1 ⋆ χ₄)(n(n + 4))` for `n` odd and
    `16·(1 ⋆ χ₄)(n'(n' + 2))` for `n = 2n'`.
  - Genus two: `N(E)` is `32·w(E)` times a coefficient of `ζ_K/ζ_F` on one ideal class (1.25, 1.26).
- **Status.**
  - Genus one: asserted for `n ≤ 60` (`siegel_count_genus2.py`). The proof is the substitution
    `u = (a + d) + i(b − c)`, `v = (a − d) + i(b + c)`.
  - Split energies `N(diag(n₁, n₂)) = 2N₁(n₁)N₁(n₂)` (`n₁ ≠ n₂`): asserted for `tr ≤ 11`.
  - `E𝒱 − 𝒱E = −2i·𝒱·Im E` in Lean (`energy_Vt_commutator`). CS-FRAMES §11.0.
- **Classical link.**
  - Jacobi's `r₂ = 4(1 ⋆ χ₄)`.
  - Hyperbolic lattice-point counting at the point `i` (the energy is `2cosh d − 2`).
  - Dedekind zeta quotients of CM extensions.
- **Could parallel.**
  - The June identity "`ζ ⋆ χ` counts lattice points", one rung up (`ℚ → F`, `ℚ(i) → K`).
  - Additive clock (shells `n`) against multiplicative clock (the count on a shell), the Cauchy and
    Dirichlet algebras of S25, with the Mellin transform between them.
  - Scalar energies `nI` give quaternion-type counts (open).

### 1.28 Every ideal counts at 2; genus characters wait for genus three (3 Dec 2026)
- **Statement.**
  - Genus two, `ℤ[i][e]` maximal at 2 (all odd `D`), criterion holding: every candidate ideal
    contributes, all with the same weight.
  - For odd `D`, parity keeps exactly half of the integral `𝒱`: `N(E) = 16·#{𝒱 integral}`. This
    proves the halving of 1.25.
  - In genus `g`, with `disc(charpoly E)` odd, the same holds when `e` is a unit at no more than one
    prime of `F` above 2.
  - When it is a unit at two or more such primes (possible from `g = 3`), a genus character of `K/F`
    at the ramified primes over 2 decides which ideals count.
- **Status.**
  - Lean (every genus): `parity_class_relations` (the linear criterion) and `norm_mod_four`
    (parity forces `𝒱𝒱ᴴ ≡ E(E + 4) (mod 4)`).
  - By hand: Hensel and Hilbert 90 at 2 (CS-FRAMES §11.9). Finite checks of the local lemmas, of the
    genus-two `D`-odd case mod 4, and of the ramified maximal case `ℚ₂(ζ₈)`, `ℚ₂(ζ₁₂)`
    (`siegel_count_two_adic.py` (e)–(h)).
  - Open: non-maximal orders at 2, and the genus-three prediction.
- **Classical link.**
  - Hensel's lemma; Hilbert 90; `(1 + i)/(1 − i) = i`.
  - Gauss's genus theory, for the predicted character.
  - Latimer–MacDuffee and Taussky–Zassenhaus for the field picture in every genus.
  - Positive unimodular lattices of rank `≤ 7` are `ℤⁿ`: every parity solution comes from some `M`
    for `g ≤ 3`, but not always from `g = 4` (`E₈`).
- **Could parallel.**
  - Genus one's `v ≡ n (2)` keeps half of `{v : |v|² = n(n + 4)}` for `n` odd, by the same proof.
  - The determinant sends a genus-`g` frame to a genus-one frame for `(det E, det(E + 4))`.

### 1.29 Genus two sits inside genus three; genus three adds a class-group character at 2 (3 Dec 2026)
- **Statement.**
  - For disjoint spectra `N₃(E₂ ⊕ n) = 3·N₂(E₂)·N₁(n)`; in general `N_{a+b} = C(a + b, a)·N_a·N_b`.
  - On indecomposable genus-three energies whose characteristic polynomial is `≡ x³ + 1 (mod 2)`,
    the candidate ideals of `K = F(i)` split by a character `ψ` of `Cl(K)/i(Cl(F))` with
    `ψ(𝔓₁) = −1`. `N₃(E)` can then vanish while integral solutions exist.
- **Status.**
  - Asserted (`siegel_count_genus3.py`, `tr E ≤ 9` and shifted families).
  - The class rule is proved by hand (Hilbert 90, ambiguous classes; CS-FRAMES §11.11).
  - The block part is in Lean for every split `a + b` (1.30); the class rule is not.
- **Classical link.**
  - Sylvester's equation; Hilbert 90.
  - Genus theory and Chevalley's ambiguous classes.
  - For `disc F = 229`, `ψ` is the genus character of `K(√ε)/K`, with `ε` a unit of the cubic field.
- **Could parallel.**
  - Genus one, two and three as a tower: each genus adds the 2-adic structure the previous one cannot
    see:
    - genus one: `v ≡ n (2)`;
    - genus two: the criterion and the stabiliser;
    - genus three: an unramified class character.
  - The sign is set by a unit of `F`, as the S68 root numbers are set by local constants.

### 1.30 Frames as module maps: blocks split in every genus (3 Dec 2026)
- **Statement.**
  - An energy `E` makes `ℤ[i]^g` a module `M_E` over `R = ℤ[i][x]`, and a frame is a symmetric
    `R`-linear map `M_E^∨ → M_E` with a norm equation and a parity condition.
  - Sylvester: if `E_a` and `E_b` share no eigenvalue, `Hom_R` between their modules vanishes. Every
    frame of `E_a ⊕ E_b` is then a product of frames, and `#𝒱(E_a ⊕ E_b) = #𝒱(E_a)·#𝒱(E_b)`.
  - `#U_g(ℤ[i]) = 4^g·g!` in every genus, so every fibre of `M ↦ (E, 𝒱)` has `4^g·g!` elements, and
    `#U_{a+b} = C(a + b, a)·#U_a·#U_b`.
  - The block embedding `Sp(2a, ℤ) × Sp(2b, ℤ) → Sp(2(a + b), ℤ)` carries energies and frames to block
    sums.
  - If `𝒱` and `i𝒱` both satisfy the parity, then `E ≡ 0 (mod 1 + i)`.
- **Status.**
  - Lean, every genus and every split: `Hub/FrameBlocks.lean`, `Hub/UnitaryCount.lean` (CS-FRAMES
    §11.12).
  - By hand: Eichler's unique decomposition gives "every frame of each block is realised" in every genus,
    hence `N_{a+b}(E_a ⊕ E_b) = C(a + b, a)·N_a·N_b`. The rank `≤ 7` classification already gives it for
    `g ≤ 3`.
- **Classical link.**
  - Sylvester's equation (1884), via Cayley–Hamilton; `det χ_A(B) = ±Res(χ_A, χ_B)`.
  - Hilbert's syzygy theorem: `M_E` has the free resolution `x − E` (the characteristic matrix).
  - Krull–Remak–Schmidt: block energies are direct-sum decompositions, unique over the 2-adic completion.
    Krull's intersection theorem and Artin–Rees make the 2-adic completion faithful.
  - Steinitz and Latimer–MacDuffee: globally the pieces are known only up to ideal class, which is where
    the genus-three character `ψ` (1.29) lives.
  - Eichler (1952): unique decomposition of positive definite lattices.
  - Witt's restriction and Garrett's pullback (S62) on the modular-forms side. The diagonal of `ℍ₂` is
    the zero locus of `χ₁₀` (Igusa), seen in `φ₁₀,₁ = η¹⁸ϑ₁²` (S66).
- **Could parallel.**
  - Hilbert's basis theorem for the ring of Siegel modular forms (Igusa's generators; `χ₃₅²` as the
    syzygy) beside the module `M_E` of one energy. Both are finitely generated over a Noetherian ring.
  - Artin–Rees is Hilbert's basis theorem for the Rees algebra. So the basis theorem, the syzygy theorem,
    Krull and Artin–Rees are one engine, and class groups mark where local decomposition stops being
    global.

### 1.31 The class number formula is BSD for `𝔾_m` (3 Dec 2026)
- **Statement.** Dedekind's formula and BSD are the weight-0 and weight-1 cases of the Bloch–Kato
  Tamagawa number conjecture: `h ↔ #Ш` (locally trivial torsors, `H¹`), `R_K ↔ R_A`, `w ↔ torsion of A
  and Â`, `r₁ + r₂ − 1 ↔ rank`. The `1/w` is a `1/#Aut` weight; in genus `g` it becomes
  `#U_g(O_K) = w^g·g!`.
- **Status.** Classical; dictionary in docs/TAMAGAWA-DICTIONARY.md. In Lean (3 Dec 2026): `#U_g = w^g·g!`
  for every ring with natural norms (`ncard_unitary_of_norm`), with `ℤ` (`2^g·g!`), `ℤ[i]` (`4^g·g!`,
  `ncard_unitary`) and `ℤ[ρ]` (`6^g·g!`, `ncard_unitary_eisenstein`); `S₂(SL₂(ℤ)) = 0`
  (`cuspForm_two_levelOne_eq_zero`, from Mathlib); `φ`'s degree-one Bell factor beside `τ`'s degree-two
  one (`euler_factors_totient_tau`); the cusp as `𝔾_m` (`qParam_eq_qParam_iff`, `exists_qParam_eq`,
  `qParam_image_halfPlane`); Tate's rule for 11a1, `c₁₁ = 5 = −v₁₁(j)` (`tate_rule_curve11a2`).
  Already present before: Mathlib's dimension formula, TauCeti's `LSeries_totient`, the corpus's
  `bell_tauAF` and `tamagawaNumberAt_curve11a2_primeEleven` (S48).
- **Classical link.** Weil and Ono (Tamagawa numbers, tori); Bloch 1980; Bloch–Kato 1990; Siegel's mass
  formula.
- **Could parallel.** Frame counts weighted by `μ_K` and classes (`ψ`) as a mass formula for `U_g`.

### 1.32 Glued energies: the glue is a ring class group (3 Dec 2026)
- **Statement.**
  - A glued energy, with characteristic polynomial `(x − n)q(x)` and not a block sum, is genus one and a
    rank-two piece glued along `ℤ[i]/c`, where `c = uᴴu` for the eigenvector `u`.
  - Every frame restricts on the eigenline to a genus-one frame (`|α|² = n(n + 4)`, every genus).
  - The glue removes the units `(i, 1)`: scalars on the pieces agree modulo `c`.
  - The parity of frame orbits is then a character of `Pic` of the fibre-product order. Its new part is
    `Pic(ℤ[ci])`, the forms `x² + c²y²`, and the prime over 2 flips the parity.
- **Status.** Asserted for `tr E ≤ 15` (`scripts/numerics/siegel_count_glued.py`). In Lean:
  - `IsFrame.eigen_norm`;
  - `frame_eigen_dotProduct`;
  - `glue_dvd_sub`, `glued_unit_scalar`;
  - `one_add_I_not_glued` (`Hub/GluedFrames.lean`).

  The rule is proved by hand in CS-FRAMES §11.13.
- **Classical link.**
  - Lattice gluing (Nikulin, Conway–Sloane).
  - Milnor squares for `Pic`.
  - Ring class groups (Gauss, Cox).
  - Quartic residue symbols: for `c = 7` the flip is `(d/7)₄`, since `(2/7) = +1`.
- **Could parallel.**
  - Iterated glues in higher genus (chains of eigenlines).
  - The 2-part of `h(ℤ[ci])` (Rédei-type questions) as the order of the parity character.

### 1.33 The full count `N(E)`: Eichler's step on `ℤ^{2g}` (3 Dec 2026)
- **Statement.**
  - In every genus, `N(E) = 4^g·g!·#realFrames(E)`. Finitely many `M` and finitely many frames have a
    given energy.
  - A realised block frame `𝒱_a ⊕ 𝒱_b` of `E_a ⊕ E_b` has realised blocks. Hence, for disjoint spectra,
    `N(E_a ⊕ E_b) = C(a + b, a)·N(E_a)·N(E_b)`.
  - Mechanism:
    - The Gram matrix `MMᵀ` splits.
    - Each unit vector of `ℤ^{2g}` lies wholly in one of the two orthogonal row spans, so the columns
      split.
    - `MᵀJM = J` keeps each column pair `(x_j, y_j)` on one side.
    - A rank count fixes the sizes.
    - A permutation in the stabiliser makes `M` a block sum.
- **Status.** In Lean, standard axioms:
  - `ncard_energyFibre`, `frames_finite` (`Hub/EnergyCount.lean`);
  - `mem_realFrames_of_fromBlocks`, `realFrames_fromBlocks`, `ncard_energyFibre_fromBlocks`
    (`Hub/BlockRealise.lean`).

  Account in CS-FRAMES §11.14.
- **Classical link.**
  - Eichler (1952): positive definite lattices decompose uniquely, and for `ℤⁿ` the indecomposables
    are the coordinate lines. The binomial is `#U_{a+b}/(#U_a·#U_b)`.
- **Could parallel.**
  - For `ℤ[ρ]` (hexagonal frames), the same argument with `μ₆` should give `6^g·g!` in place of
    `4^g·g!`.
  - For glued energies, the realised frames are not products. The fibre-product order of 1.32 then
    replaces the binomial.

### 1.34 Frames are principal polarizations on `E_i^g`; the Gaussian `E₈` (3 Dec 2026)
- **Statement.**
  - A frame `(E, 𝒱)` with `E ≥ 0` is a unimodular positive definite Hermitian `ℤ[i]`-lattice of rank
    `g` with a symplectic basis. Equivalently, it is a principal polarization on `E_i^g`.
    - Gram matrix: `S = frameGram E 𝒱`.
    - Complex structure: `K = S⁻¹J`.
  - It is realised by `Sp(2g, ℤ)` exactly when the lattice is the standard one: the product
    polarization.
  - Every frame is realised for `g ≤ 3`, but not from `g = 4` on. The first exception is the Gaussian
    `E₈` at `E = 2·I₄`, `𝒱 = 2·(0 A; Aᵀ 0)` with `AAᴴ = 3`.
  - In genus four, a frame is realised exactly when its Gram matrix has an odd diagonal entry.
- **Status.**
  - In Lean (`Hub/GaussianE8.lean`, standard axioms):
    - the parity obstruction in every genus;
    - the `E₈` frame, with a certificate against `CartanMatrix.E 8`;
    - unrealised frames in every genus `≥ 4`, via Eichler's step;
    - `frameGram = MMᵀ`.
  - By hand: `g ≤ 3`. TauCeti has the rank `≤ 7` classification; the bridge is not written.
  - Asserted: the census of `2·I_g` (`scripts/numerics/frames_gaussian_e8.py`).

  Account in CS-FRAMES §11.15.
- **Classical link.**
  - Principal polarizations on `E^g` and unimodular Hermitian forms (Hayashida–Nishi 1965).
  - Mordell's `E₈`.
  - Elliptic fixed points of `Sp(2g, ℤ)` (Gottschling 1961 for `g = 2`).
- **Could parallel.**
  - Over `ℤ[ρ]` (the hexagonal frames), the same question is about principal polarizations on `E_ρ^g`.
    The prediction made here, that the Eisenstein `E₈` would give the first exception in genus four, was
    wrong. The Eisenstein `E₈` carries a `(1, 1, 3, 3)` polarization, not a principal one. The first
    exception at `ρ` is the Coxeter–Todd lattice in genus six (1.36).
  - The Schottky form (S44) at the `E₈` point decides whether that polarized `E_i⁴` is a Jacobian.
    Done in 1.35: it is Varley's fourfold, not a Jacobian.

### 1.35 Realised frames are the Jacobian points; the `E₈` frame is Varley's fourfold (3 Dec 2026)
- **Statement.**
  - A frame is Beauville's Gaussian lattice (`ℤ^{2g}`, `S`, `i = K = J·S`) with a chosen symplectic
    basis.
  - It is realised exactly when `K` is `Sp(2g, ℤ)`-conjugate to `J`.
  - Equivalently, its principally polarized abelian variety lies in the closure of the Jacobian locus.
    In genus four, that is exactly when Schottky's form vanishes at its period point.
  - The `E₈` frame is Varley's fourfold.
    - Its automorphism group is `G₃₁`, the centraliser of Springer's regular element of order 4 in
      `W(E₈)`.
    - Its even theta constants have `θ⁸ = (0, c, c/16)` on the orbits of sizes `(10, 6, 120)`.
    - So `J/f₄² = 35/81` there. This is proved (CS-FRAMES §11.17): `|θ|²` is a signed theta series of
      `E₈` at `τ = i/2`, the `E₄` values at `2i`, `i/2` and `(1+i)/2` give the magnitudes, and
      Riemann's quartic relation fixes the phase.
- **Status.**
  - In Lean (`Hub/FrameComplex.lean`, standard axioms):
    - `K² = −1`, `KᵀSK = S` and `K ∈ Sp`;
    - `frameGram_inj`;
    - `mem_realFrames_iff_conj`;
    - the `E₈` frame's `K` on the simple roots (`e8Gauss`).
  - By hand: realised ⟺ on the Jacobian locus (Beauville §4.2 with unique decomposition).
  - Asserted (`scripts/numerics/frames_schottky.py`): the group of order 46080 generated by 60 complex
    reflections, the exact period point in `ℚ(i)`, and the orbit pattern. Schottky values are printed.
  - Code route (4 Dec 2026, script (h), CS-FRAMES §11.20): `√2·E₈` as Construction A over `ℤ[i]` with
    `P·K = i·P`. The characteristic signs factor over `ℤ[i]⁴` with eighth roots of unity (asserted). The
    enumerators are `2θ₃⁴θ₄⁴ : 0 : 2θ₃⁸` (printed). The ratio 2 is `θ₃(i)⁴/θ₄(i)⁴ = |1 + i|²`. Not in Lean.

  Account in CS-FRAMES §11.16 and §11.20.
- **Classical link.**
  - Beauville, *Abelian varieties associated to Gaussian lattices* (arXiv:1112.2843).
  - Varley (1986); Debarre (1987).
  - Igusa (1981), Schottky's form.
  - Carter (1972), uniqueness of `i` on `E₈`.
  - Springer (1974), regular elements: `d = 30` is the Coxeter (Petrie) plane of the June atlas, and
    `d = 4` is our tangent space `ℂ⁴`.
  - Shephard–Todd, `G₃₁` and `G₃₂`.
- **Could parallel.**
  - The Eisenstein `E₈` at `ρ`: a fourfold with automorphism group `G₃₂`, but `(1, 1, 3, 3)`-polarized.
    The principal analogue at `ρ` is the Coxeter–Todd sixfold (1.36).
  - The Leech lattice with its `i` (Beauville, Example 2): a Gaussian polarization on `E_i^{12}`; its
    theta constants are in 1.37.
  - Step 1 of CS-FRAMES §11.17 (`|θ_m|²` as a signed lattice theta series at `i/2`) works for every
    frame. It should give the thetanulls of the Eisenstein `E₈` and of the genus-six frames the same
    way.

### 1.36 Frames at `ρ`: the Eisenstein `E₈` is not principal; the Coxeter–Todd sixfold (3 Dec 2026)
- **Statement.**
  - A hexagonal frame is an integral symmetric `G` with `G J G = 3J` and `G ≡ J (mod 2)`.
    - Equivalently, it is a principal polarization on `E_ρ^g`: a unimodular Hermitian `ℤ[ω]`-lattice
      with a symplectic basis.
    - The real Gram matrix is `S = G/√3`.
    - The realised frames are `M G₀ Mᵀ` with `G₀ = (2 −1; −1 2)`, the base point `ρ·1`.
  - A realised frame has a vector of norm `2`. A unimodular `G` is never a frame, since a frame has
    `det G = ±3^g`.
  - The Eisenstein `E₈` (`E₈` with a fixed-point-free `ω`) is a `(1, 1, 3, 3)`-polarized `E_ρ⁴`, with
    automorphism group `G₃₂`. Its principal neighbours are all `ℤ[ω]⁴`.
  - Every frame at `ρ` is realised for `g ≤ 5`: for `g ≤ 4` by Hermite's constants, for `g = 5` by
    Feit.
  - The first unrealised frame is the Coxeter–Todd lattice `K₁₂` in genus six.
    - Its automorphism group is `G₃₄` (order 39191040).
    - The period point lies in `M₆(ℚ(√−3))`.
    - No thetanull vanishes there. `|θ|² = 1 : 1/3 : 1/9` on the orbits of sizes 1, 378 and 1701 of
      the even characteristics: proved (4 Dec 2026) from the hexacode and one CM value of the cubic
      theta function, `T(τ₀) = (1 + √−3)·T(2i/√3)`.
  - `E₈ ⊗ ℤ[ω]` is an unrealised frame in genus eight.
- **Status.**
  - In Lean (`Hub/HexFrames.lean`, standard axioms):
    - the definitions, and the action of `Sp(2g, ℤ)`;
    - the norm-2 vector of realised frames;
    - the unimodular obstruction and `E₈`;
    - the certificate for `(1, 1, 3, 3)`;
    - `k12Frame` as a frame, and its non-realisation.
  - Asserted (`scripts/numerics/frames_eisenstein.py`):
    - the group orders;
    - `Z` exact;
    - the orbits;
    - the class sums of `K₁₂/2K₁₂`;
    - the Hadamard relation `T₀ = 6T₄ + 32T₆ + 27T₈`;
    - `Θ_{K₁₂} = a⁶ − (4/3)a³c³ + (4/3)c⁶`.
  - Printed only: the theta constants and `Θ(τ₀)/Θ(4τ*) = 1024/79`.
  - In Lean (`Hub/K12Theta.lean`, 4 Dec 2026, standard axioms): `k12_theta_ratios`, the ratios
    `3F₄ = F₀`, `9F₈ = F₀`, `F₀ = (16/3)A⁶ ≠ 0` for the signed lattice sums `F_m`.
  - In Lean (`Hub/ThetaPoisson.lean`, `Hub/K12ThetaConst.lean`, 4 Dec 2026, standard axioms): the
    Poisson identity for `|θ[a, b](Z)|²` in every genus, the period point of a frame
    (`S_Z = G/c`), and `k12_thetaNull_ratios`: `3|θ[m₄]|² = |θ[0]|²`, `9|θ[m₈]|² = |θ[0]|²`,
    `θ[0] ≠ 0` at the Coxeter–Todd point. Not in Lean: the orbit decomposition.

  Account in CS-FRAMES §11.18 and §11.19.
- **Classical link.**
  - Grushevsky, *The Coxeter–Todd abelian sixfold, `Γ₀₀`, and big Schottky* (arXiv:2611.02013,
    1 Nov 2026): this sixfold, not a Jacobian, no even thetanull vanishing.
  - Feit (1978): unimodular Hermitian `ℤ[ω]`-lattices up to rank 12, where this lattice is `U₆`.
  - Coxeter–Todd (1953).
  - Mitchell (1914); Conway–Sloane (1983), `6·PSU₄(3)·2`.
  - Shephard–Todd, `G₃₂` and `G₃₄`.
  - Hermite's constants up to dimension 8 (Blichfeldt).
- **Could parallel.**
  - The prime `2`, not the isogeny of degree `3⁶`, proved `1 : 1/3 : 1/9`: the hexacode turns the
    genus-six sums into weight enumerators in two coset sums `A`, `B`, and `A/B = ±√−3`. The same
    move should work for any Construction-A frame (`E₈` at `i` from the Hamming code). It does not
    reach the Leech lattice over `ℤ[ω]`, which is not principal (1.37).
  - The pair Varley (`i`, genus 4, `G₃₁`) and Coxeter–Todd (`ρ`, genus 6, `G₃₄`) as the first
    unrealised frames of the two CM points.
  - The step between orbits of `|θ|²` is the norm of the ramified prime: `|√−3|² = 3` at `ρ` and
    `|1 + i|² = 2` at `i` (CS-FRAMES §11.20).
  - Why the code proof is cleaner at `ρ`: hexagonal frames have `G ≡ J (mod 2)`, an `Sp(2g, ℤ)`-invariant
    condition. Gaussian frames have `G ≡ J·K`, so at `i` the signs need eighth roots of unity and
    two-variable coset sums.
  - ~~The Leech lattice over `ℤ[ω]` (rank 12) as a frame in genus 12.~~ Corrected 4 Dec 2026 (1.37): it
    is unimodular, so it is `(1⁶, 3⁶)`-polarized, like the Eisenstein `E₈`. The genus-12 Leech frame lives
    at `i`.

### 1.37 The Leech lattice: `(1⁶, 3⁶)` at `ρ`, principal at `i` (4 Dec 2026)
- **Statement.**
  - At `ρ`, the complex Leech lattice `Λ` (built from the ternary Golay code, automorphism group `6·Suz`)
    has Riemann form of type `(1⁶, 3⁶)`. The obstruction is `det G = 1 ≠ 3¹²`, the same as for the
    Eisenstein `E₈`.
    - Its principal neighbours are `θΛ + C` with `C` a Lagrangian of `Λ/θΛ ≅ 𝔽₃¹²`. None has a vector of
      norm 2, so none is realised.
    - One of them is `K₁₂ ⊕ K₁₂`: the Leech lattice is two Coxeter–Todd lattices glued along `𝔽₃⁶`.
    - The Golay coordinates give an indecomposable one, with 1188 vectors of norm 4.
  - The 196560 minimal vectors fill 65520 classes of `Λ/θΛ`, three to a class.
  - `Θ_Λ(τ₀) = 15·Θ_{K₁₂}(τ₀)²` at the Coxeter–Todd frame point `τ₀ = 1/2 + i/(2√3)`. This follows from
    the Borweins' `E₄ = a⁴ + 8ac³`, `Δ = b⁹c³/27` and `a(τ₀) = 0`.
  - At `i`, the Leech lattice with `i = ε_S·π` is a principal frame in genus 12 (Beauville).
    - `π` is a fixed-point-free involution in `M₂₄`, and `S` a dodecad swapped with its complement.
    - `|U(Λ, i)| = 2012774400 = 8|G₂(4)|`.
    - The 8390656 even theta constants fall into six orbits, of sizes 262080, 1965600, 2016, 4193280,
      1965600 and 2080. On them `|θ|²` is in the ratio `2 : 1 : 1 : 1/2 : 0 : 0` (numerics).
    - So 1967680 even thetanulls vanish, and the steps are again `|1 + i|² = 2`.
- **Status.** Script `scripts/numerics/frames_leech.py`: all of the above is asserted exactly except the
  `|θ|²` ratios, which are printed. Account in CS-FRAMES §11.21.
  - Lean at `i`, parked 4 Dec 2026: `Hub/LeechFrame.lean` (integer certificates) and
    `Hub/LeechGolay.lean` (the 4096 Golay words give `128 : 64 : 32 : 0` at four characteristics) are
    built. The analytic step to `|θ|² = 4 : 2 : 1 : 0` is a draft in `tau-track/parked/LeechTheta.lean`.
- **Classical link.**
  - Complex Leech lattice: Conway–Sloane, *SPLAG*; Wilson (1983), `6·Suz`.
  - Beauville (arXiv:1112.2843), Example 2.
  - The Borweins' cubic theta functions (Borwein–Borwein–Garvan); `Θ_Λ = E₄³ − 720Δ`.
  - No unimodular Hermitian `ℤ[ω]`-lattice of rank 12 has trace minimum 6: Feit (1978), as cited by Nebe
    (arXiv:1910.06587, §8).
- **Could parallel.**
  - The ladder by codes: hexacode → `K₁₂` at `ρ`; Hamming → `E₈` (Varley) at `i`; Golay → Leech at `i`.
  - The `i`-fixed characteristics: 4096 = 2080 + 2016, the split of genus-6 characteristics. There the
    theta constants are 0 and 1.
  - `Θ_Λ/Δ = j − 720` gives `−720` at `ρ` and `1008` at `i`. The `τ`-side constants of the Leech lattice
    (65520, 691) are what the frame points see.

### 1.38 Quaternions on `E₈` and `E₈ ⊕ E₈`; the Leech lattice only Lipschitz (4 Dec 2026)

- **Status.** PARI checks with exact integer matrices (CS-FRAMES §11.22). In Lean 4 Dec 2026
  (`Hub/E8Hurwitz.lean`): the Hurwitz action `e8Hurwitz`, the similitude law, `E₈ = 𝒪e₁ ⊕ 𝒪e₂`, a
  commuting `c` with `c² = −1`, and the swap on `E₈ ⊕ E₈`. The commutant counts are asserted by
  `scripts/numerics/e8_hurwitz.py`, not in Lean.
- **Statement.**
  - `E₈` carries Hurwitz quaternions. Their commutant has order 1920. It contains 140 commuting
    square roots of `−1`, which give `ℍ ⊗ ℂ`, and 10 commuting square roots of `+1`.
  - On `E₈ ⊕ E₈` the commutant is the commutant on `E₈`, squared, extended by the swap of the summands. The
    swap gives the split-biquaternion algebra `ℍ ⊕ ℍ`.
  - On the Leech lattice with Beauville's `i`, only the Lipschitz order is found. The commutant has order
    24 192 = 2·|G₂(2)|. It has no commuting square root of `−1`.
- **Classical link.** The Hurwitz order and `E₈` (Coxeter; Conway–Sloane, *SPLAG*). Wilson's quaternionic
  Leech lattice, with group `2·G₂(4)`. `G₂` is the automorphism group of the octonions.
- **Could parallel.**
  - Left and right quaternion multiplication generate `ℍ ⊗ ℍ^op ≅ M₄(ℝ)`, which corresponds to
    `SO(4) = SU(2) × SU(2)`.
  - The same splitting gives self-dual and anti-self-dual 2-forms. TauCeti has `Riemannian/SelfDual/`.
  - `G₂` manifolds: `G₂` is the stabiliser of a spinor of `Spin(7)`, and of the 3-form `φ` and its dual
    4-form `∗φ`.
  - `E₈ ⊕ E₈` versus `D₁₆⁺`: the two lattices are first separated in genus 4, by Schottky's `J` (S44).

### 1.39 The Serre point: Siegel theta series are thetanulls of tensor products (4 Dec 2026)

- **Status.** In Lean, 4 Dec 2026 (`Hub/SerrePoint.lean`, steps B3 and B4 of `REVIEW-2026-12-04` §4.2):
  `siegelTheta_eq_thetaNullChar` (`Θ_L(Z) = θ(Z ⊗ G)` for any basis of `L`), `siegelTheta_e8`
  (`Θ_{E₈}(Z) = θ(Z ⊗ C₈)` in the simple-root basis), `schottky_eq_serrePoint`
  (`J⁽ⁿ⁾(Z) = θ(Z ⊗ (C₈ ⊕ C₈)) − θ(Z ⊗ G_{D₁₆⁺})`). Lattice isometries to `Sp(2rh, ℤ)`: by hand.
  Step B5, same day: `J⁽⁴⁾ ≠ 0` with no input (`Hub/SchottkyCount.lean`, `schottky_four_ne_zero`), so the two
  tensor products `A ⊗ (E₈ ⊕ E₈)` and `A ⊗ D₁₆⁺` have different thetanulls for some fourfold `A`. The witness
  is the `D₄` coefficient, by kernel counts of root configurations (`Hub/D4Count.lean`).
  Step B7, same day (REVIEW-2026-12-04 G2, G5):
  - `Hub/CodeTheta.lean`: in genus 1 the theta series of binary Construction A is the weight enumerator in
    `θ₃(2τ)`, `θ₂(2τ)` (`thetaSeries_constructionA`), so `E₄ = W_{H₈}` (`E₄_eq_hamming8_enum`); `⊕` of codes is
    `⊕` of lattices and the product of enumerators, the monoidal law at the level of codes. Classical:
    Broué–Enguehard (1972); the genus-`g` version (Runge 1996) is not formalised.
  - `Siegel/JacobiDimBound.lean`, `Siegel/PhiFourteen.lean`: `dim J^cusp_{k,1} ≤ dim S_k + dim S_{k+2}` in every
    weight; a line lifts to a Hecke eigenform; `χ₁₄` (Eichler–Zagier 1985, Maass 1979, Kohnen 1980).
- **Statement.**
  - Let `L` have Gram matrix `G` (rank `r`) and let `Z ∈ ℍ_h`. Then `Z ⊗ G ∈ ℍ_{rh}`, and
    `Θ_L^{(h)}(Z) = θ(Z ⊗ G)`: the degree-`h` Siegel theta series of `L` is the Riemann thetanull at the
    period matrix of `A_Z ⊗ L` (Serre's tensor construction).
    - Write `x ∈ Lʰ` as an integer `r × h` matrix `N`. Then `tr(NᵀGN·Z) = vec(N)ᵀ(Z ⊗ G)vec(N)`.
  - `⊕` of lattices goes to block sums, so `Θ_{L⊕M} = Θ_L Θ_M` (`siegelTheta_orthSum`) is the product rule
    for thetanulls at block-diagonal points. Lattice isometries go to `Sp(2rh, ℤ)`.
  - Schottky's `J⁽⁴⁾(Z) = θ(Z ⊗ G_{E₈⊕E₈}) − θ(Z ⊗ G_{D₁₆⁺})`: the two tensor products `A ⊗ (E₈ ⊕ E₈)` and
    `A ⊗ D₁₆⁺` of a fourfold `A` have the same thetanull up to genus 3 and differ at genus 4.
- **Reading for Hodge** (source-checked 4 Dec 2026; `REVIEW-2026-12-04` §4.3 has the sources).
  - `E ⊗ E₈` is `E⁸` as a variety, so at the point every Hodge class is a product of divisors, for every `E`.
  - The fourfold `E ⊗ 𝒪_Hur` is **not** on a type III family. Its form has square discriminant, which is
    Shimura's exceptional case `m = 2`. Its PEL curve is `{E′ ⊗ 𝒪 ≅ E′⁴}`.
  - The eightfold `E ⊗ E₈` (`m = 4`) is on a 6-dimensional type III family, whose generic member is simple
    with `End⁰ = D`. That member carries Murty's exceptional classes in `H⁸` (S47-SOURCES, "Type III
    failure"), and at `E ⊗ E₈` they are intersections of divisors.
  - The discriminant is again a square: Abdulali's `m = 4` case, `Spin(6,2)` by triality.
  - `E₈ ≅ 𝒪²` holds as modules only. As a Hermitian lattice, `E₈` is the `P`-modular one (Bachoc–Nebe), not
    `𝒪 ⊥ 𝒪 = D₄ ⊕ D₄`.
- **Classical link.** Serre's tensor construction; the theta series of a lattice as a thetanull (Igusa;
  Freitag); Schottky (1888) and Igusa (1981) for `J`; Albert's classification; Shimura (1963) for the
  exceptional cases; Murty (1984), Milne (1999); Abdulali (2002); Bachoc–Nebe (1997).
  - Our link reaching a classical result: B1's commutant of order 1920 (`e8_hurwitz.py`) is the Hermitian
    automorphism group `2^{1+4}_−.Alt₅` of `E₈` over the Hurwitz order (Nebe's catalogue, E8H).
- **Could parallel.**
  - The monoidal functor lattices → Siegel points, under the frames of CS-FRAMES (a frame is the case `h = 1`).
  - Siegel–Weil: `Θ_{E₈}^{(g)}` as an Eisenstein series, since `E₈` is alone in its genus.
  - Physical reading (analogy; `PHYSICS-LINKS.md` B1). `E₈ ⊕ E₈` and `D₁₆⁺` are the lattices of the two heterotic
    strings, and `Θ⁽ᵍ⁾` is the lattice part of the genus-`g` partition function. B5 (`schottky_four_ne_zero`) is then
    the statement that the two partition functions first differ at genus 4. Nearby: the corpus's `χ₁₀`
    (`KohnenTen`) is Igusa's `Φ₁₀`, whose inverse counts dyon microstates (Dijkgraaf–Verlinde–Verlinde;
    PHYSICS-LINKS A23 item 5).

### 1.40 The discriminant along the product locus: `χ₁₀ = z²·(Δ ⊠ Δ) + O(z⁴)`, and the parity that fixes it (4 Dec 2026)

- **Status.**
  - Lean (S73, `S73/DiagonalOrderTwo.lean`, 43d390a): the index-one Fourier–Jacobi slice of `χ₁₀` vanishes on
    `z = 0` to order exactly two, `∂_z²φ_{10,1}(τ, 0) = −8π²Δ(τ)` (`orderTwo_chiTen`); `χ₁₀` vanishes on the
    block-diagonal locus (`S52/DiagonalVanishing`, `apply_diag_eq_zero`). The whole form,
    `∂_z²χ₁₀(diag(τ, τ′)) = −8π²Δ(τ)Δ(τ′)`, is S73's `orderTwo_chiTen_diag` (`S73/DiagonalOrderTwoFull.lean`,
    a6eec70).
  - The same in G5's language (`Siegel/JacobiDimBound.lean`, 9621d36): the Taylor map
    `d ↦ (χ₀, χ₂) = (φ(·, 0), ∂_z²φ(·, 0)) ∈ S_k × S_{k+2}` is the 2-jet of the index-one slice across `z = 0`,
    and it is injective in every weight. Vanishing on `z = 0` is forced exactly when `S_k = 0`; among the
    weights where the jet space is a line (`k = 10, 12, 14`) that is `k = 10, 14`. By hand: `φ_{14,1} = φ_{10,1}E₄`
    gives the transverse coefficient `−8π²ΔE₄` at weight 14, while `φ_{12,1}(τ, 0) = 12Δ ≠ 0`
    (`JacobiDimTwelve`), so `χ₁₂` does not vanish there.
- **Statement.**
  - Genus 1: `Δ` has a simple zero at the cusp, the non-separating node (the Tate curve, DICTIONARY §9 "the
    node"): `12λ = δ₀` on `M̄_{1,1}`.
  - Genus 2: `χ₁₀` vanishes to order 1 along `δ₀` and to order 2 along `δ₁`, whose image in `A₂` is the
    product locus `H₁ = {E_τ × E_τ′}` (the separating node, the composition of the modular operad, §9):
    Mumford's `10λ = δ₀ + 2δ₁` on `M̄₂`. The leading transverse coefficient is `Δ(τ)Δ(τ′)`: the discriminant
    is multiplicative across the composition, up to the square of the normal coordinate `z`.
  - The square root: `χ₅`, weight 5 with the non-trivial character of `Sp(4, ℤ)` (through
    `Sp(4, 𝔽₂) ≅ S₆`, the sign), `χ₅² = χ₁₀`, vanishing to order 1 on `H₁`. Under
    `ι = diag(1, −1, 1, −1)`, `z ↦ −z`, a form of weight `k` with trivial character is multiplied by
    `det(D)^k = (−1)^k`, and `ι ≡ 1 (mod 2)` is in the kernel of the character, so `χ₅` is odd in `z` and every
    even-weight form is even (S73 `deriv_fjCoeff_zero`). Index-½ slice of `χ₅`: `η⁹ϑ₁`, and
    `φ_{10,1} = −(η⁹ϑ₁)²` in the corpus's normalisation (`phiTen`).
  - `ι` acts on `H¹(E × E′) = H¹(E) ⊕ H¹(E′)` as `(+1, −1)`, so on `H²` as `+1` on the diagonal blocks and `−1`
    on the cross term `H¹(E) ⊗ H¹(E′)`: its eigenspaces are the split (key fact, 25 Nov 2026), and the
    coordinate `z` is the cross term's. On `ΛH¹(E × E′) = ΛH¹(E) ⊗̂ ΛH¹(E′)` it is the partial parity
    `(−1)^{F_{E′}}`, and `(−1)^F = (−1)^{F_E}(−1)^{F_{E′}}` (the Koszul sign: the parity is monoidal). The
    product locus is where a partial parity is realised by a symmetry of the period point.
- **Classical link.**
  - Igusa (1962, 1964): `χ₁₀`, `χ₅` as products of the ten even theta constants, vanishing on the reducible
    locus. Mumford (1983): `10λ = δ₀ + 2δ₁`. Gritsenko–Nikulin (1997): `χ₅` as a Borcherds product with first
    Fourier–Jacobi coefficient `η⁹ϑ₁` (`[memory]`).
  - Our link reaching a classical result: S73's constant `−8π²` comes from `S₁₂ = ℂΔ` and `A(1, ±1, 1) = 1`
    only. With `φ_{10,1} = −η¹⁸ϑ²` (`ϑ = thetaOne`) and `ϑ(τ, 0) = 0` it gives `−2η¹⁸ϑ′(0)² = −8π²η²⁴`,
    that is `ϑ′(0)² = 4π²η⁶`: Jacobi's derivative formula (1829), squared, from a dimension count. The sign
    is read off at the cusp: **`ϑ′(τ, 0) = −2πη(τ)³`**. Since `ϑ = −θ₁` for the classical
    `θ₁(τ, z) = 2q^{1/8} sin πz − ⋯`, this is `θ₁′(0) = 2πη³`. In Lean, standard axioms
    (`Siegel/ThetaOneDerivative.lean`, 4 Dec 2026: `fjCoeff_chiTen_two_eq_phiTen`,
    `deriv_thetaOne_zero_sq`, `deriv_thetaOne_zero`; PROOF-OUTLINES 32). No product formula is used:
    the square comes from `S₁₂ = ℂΔ` and `A(1, ±1, 1) = 1`, the sign from the leading terms at `i∞`.
- **Could parallel.**
  - A ladder of theta-constant products, each detecting a special locus: `Δ` (three even characteristics,
    genus 1, the node), `χ₁₀` (ten, genus 2, products), `χ₁₈` (thirty-six, genus 3, the hyperelliptic locus,
    `[memory]`), Schottky's `J⁽⁴⁾` (genus 4, the Jacobian locus; S72 B5 in Lean).
  - Values on the divisor: the CM products of the corpus (`E_i × E_i`, `E_i × E_ρ` over `ℚ(ζ₁₂)`, S67) lie on
    `H₁`, so `χ₁₀` is zero there and its transverse coefficient `Δ(i)Δ(ρ)` is what remains: products of
    Chowla–Selberg periods, with `log|Δ|` given by the Kronecker limit formula (S54 K1). This is where the
    divisor meets L-functions: `L′/L(0, χ_{−4})`, `L′/L(0, χ_{−3})`, not the spinor L-function of `χ₁₀`
    (which is `ζ(s − 9)ζ(s − 8)L(f₁₈, s)` and is not seen on `H₁`).
  - Physics (S73-PLAN §7, PHYSICS-LINKS C8): the double pole of `1/χ₁₀` on `H₁` as a wall of marginal stability
    (Dijkgraaf–Verlinde–Verlinde).

### 1.41 The parity as a reflection, and the parity ladder (4 Dec 2026)

- **Status.**
  - Lean: genus one, `ϑ′(τ, 0) = −2πη(τ)³` (`Siegel/ThetaOneDerivative.lean`, `deriv_thetaOne_zero`). Genus two,
    the square: `∂_z²χ₁₀ = −8π²Δ(τ)Δ(τ′)` (S73 `orderTwo_chiTen_diag`).
  - Lean (`Siegel/ParityGenusTwo.lean`, P1): `ι` acts as `−s_v` on `ω^⊥` (`act_iota_eq_neg_reflect`); `ω^⊥ = ℤv ⊕
    cross`, cross term of signature `(2, 2)`; the 2-plane of a symmetric `Z` is orthogonal to `v` iff `Z` is
    block-diagonal (`plane_perp_parityVec_iff`); 10 even and 6 odd characteristics, parity = Arf invariant
    (`card_charForm_zero`); `∂_z(η⁹ϑ)(τ, 0) = −2πη¹²` (`deriv_eta_nine_thetaOne_zero`).
  - Classical, not in Lean: `χ₅` and its slice `η⁹ϑ`.
- **Statement.**
  - For `V = H¹(E) ⊕ H¹(E′)` with `ω = ω₁ + ω₂`, `ω^⊥ = ℤv ⊕ (H¹(E) ⊗ H¹(E′)) ≅ ⟨−2⟩ ⊕ 2U`, where
    `v = ω₁ − ω₂`.
  - `ι = diag(1, −1, 1, −1)` acts there as `−s_v`: `+1` on `v` (the diagonal blocks, where theta lives) and `−1`
    on the cross term (where `Hom(E, E′)` lives).
  - The product locus `H₁` is the mirror of `v`, the symmetric space of `O(2, 2) = Stab(v)`. The split
    (25 Nov 2026) is the eigenspace decomposition of one reflection.
  - Ladder: the normal derivative of the odd form across the parity's fixed locus is an eta power.
    - Genus 1: `[−1]` on `E_τ`; `ϑ′(τ, 0) = −2πη³`.
    - Genus 2: `ι` on `ℍ₂`, which is `[−1]` on the elliptic variable of the Fourier–Jacobi coefficients;
      `∂_z(η⁹ϑ)(τ, 0) = −2πη¹²`, so `∂_zχ₅|_{H₁} ∝ η(τ)¹²η(τ′)¹²`. Its square is S73's result.
- **Classical link.** Gritsenko–Nikulin (1997): `2U ⊕ ⟨−2⟩` and `χ₅` as the reflective Borcherds product with
  divisor `H₁` (`[memory]`, to be source-checked). Humbert (1899): `H₁` as the discriminant-1 Humbert surface.
  Our link reaching a classical result: the genus-one rung is Jacobi's derivative formula, obtained here from
  the genus-two rung (`S₁₂ = ℂΔ`), not the other way round.
- **Could parallel.**
  - The 16 genus-two characteristics, 10 even and 6 odd, as the two parity sectors (PHYSICS-LINKS A25).
  - Other Humbert surfaces `H_Δ` as Hodge loci of `A₂`, divisors of other Borcherds products; CM products sit
    on their intersections.
  - Genus 3: the hyperelliptic involution and `χ₁₈`, as the next rung (not checked).
  - Account: `docs/GENUS-TWO-GOALS.md` §3.

### 1.42 Half-integral weight carried by `θ` alone: `h·θ = φ(4τ, 0) + q·φ(4τ, 2τ)` (4 Dec 2026)

- **Status.** Lean, `Siegel/PlusSpace.lean` (GENUS-TWO-GOALS P2 stage 1), standard axioms: `plusP_modular`,
  `qser_discPart_mul_theta`, `differentiableOn_qser_discPart`, `qser_discPart_smul`, `qser_phiC0_smul`.
  Stage 2 (`Siegel/PlusSpaceCusps.lean`): the structure `PlusCuspForm k` for `S⁺_{k−½}(Γ₀(4))`, with vanishing
  at every cusp in the norm form `‖h(γz)‖²/|cz + d|^{2k−1} → 0`; Jacobi cusp forms of weight `k = 2m ≥ 4` land
  there (`toPlusCuspForm`), injectively. Stage 3 (`Siegel/PlusSpaceConverse.lean`): the converse
  `h ↦ h₀θ_{1,0} + h₁θ_{1,1}` (`PlusCuspForm.toJacobiForm`), with both round trips the identity, so
  `J^cusp_{k,1} ≅ S⁺_{k−½}(Γ₀(4))` for even `k ≥ 4`. Kohnen's isomorphism and the non-cusp `M⁺` are not done.
  Stage 4 (`Siegel/PlusSpaceLevel.lean`): level `4N` for every index `N`, with `P_N = Σ_{j mod 2N} e(j²τ)φ(4Nτ, 2jτ)`
  and `h·θ = P_N` (1.43).
- **Statement.**
  - For `φ ∈ J_{k,1}` with coefficients `c(4n − r²)`, let `h = Σ_{N ≡ 0, 3 (4)} c(N)q^N` and `θ = Σ q^{s²}`.
  - `P(τ) = φ(4τ, 0) + q·φ(4τ, 2τ)` has integral weight `k` on `Γ₀(4)`: the values of `φ` at `z = 0` and at
    the 2-torsion point `z = τ′/2` of `τ′ = 4τ`, moved by the modular and elliptic laws.
  - `hθ = P`: the pairs `(N, s)` with `N ≡ −s² (mod 4)` come from the first term, those with
    `N ≡ −(s − 1)²` from the second.
  - So the half-integral weight sits entirely in `θ`: `h = P/θ`, and the square law `j² = χ₋₄(d)(cz + d)`
    gives `h(γz) = j^{2k−1}h(z)` for even `k`.
- **Classical link.** Eichler–Zagier (1985), Theorem 5.4 and §5 (the theta decomposition and
  `J_{k,1} ≅ M⁺_{k−1/2}`); Kohnen (1980) for the plus space. The theta multiplier and its square law are
  Tau Ceti's (Shimura 1973, (1.9)–(1.11)). Our link reaching the classical transformation law: it comes from
  `φ` at two points and the square law only, with no square-root branch and no generators of `Γ₀(4)`.
- **Could parallel.**
  - Level `4N` (done, stage 4): the evaluations at the `2N` points `z = jτ′/2N`, `j mod 2N`, of `E_{τ′}` give
    weight `k − ½` on `Γ₀(4N)`; see 1.43.
  - The parity: `z = 0` and `z = τ′/2` are two of the four points of `E_{τ′}` fixed by `[−1]`; the other two,
    `1/2` and `(τ′ + 1)/2`, may give the other theta characteristics (1.41's ladder; not checked).
  - The cusp condition without square roots: `|h|γ|²` is `‖h(γz)‖²/|cz + d|^{2k−1}`, and `|j(γ′, w)|² = |c′w + d′|`
    on `Γ₀(4)` makes it 4-periodic for every `γ`. The same device should handle any multiplier of modulus 1.
  - The converse runs on two elements of `Γ₀(4)` only: `(1 0; 4 1)` and `(3 2; 4 3)` carry `(τ − d)/4` to
    `−1/(4τ) + d/4`, and the plus condition turns the two laws into the `2 × 2` `S`-matrix
    `√τ^{2k−1}·(1 + i)/2·(1 1; 1 −1)` of `(h₀, h₁)`. The thetas carry `√τ·(1 − i)/2·(1 1; 1 −1)`, the
    conjugate matrix. These are the Weil representation of the discriminant group `ℤ/2` of the index-one
    lattice `⟨2⟩` and its dual (Eichler–Zagier §5; normalisations from memory, not source-checked). The same
    two-element argument should work at level `4N` with the discriminant group `ℤ/2N` (stage 4).
  - Account: `docs/GENUS-TWO-GOALS.md` §4, P2.

### 1.43 Laws of half-integral weight form a graded monoid: theta, eta and Jacobi data together (4 Dec 2026)

- **Status.** Lean, standard axioms. `Siegel/PlusSpaceLevel.lean`: `plusPN_modular`, `qser_cStar_mul_theta`,
  `qser_cStar_smul`, `cStar_eq_zero`, `qser_cStar_fourierJacobi_smul`. `Siegel/HalfIntegralLaw.lean`:
  `HalfIntegralLaw` and its monoid laws, `thetaScaled_smul`, `halfIntegralLaw_of_integral`,
  `halfIntegralLaw_etaQuotient`, `halfIntegralLaw_chiTen`, Tunnell's four forms (GENUS-TWO-GOALS P2 stage 4).
  `Siegel/TunnellSeries.lean` (5 Dec 2026): `eta_eight_mul_eta_sixteen`, `tunnell_eq_theta`,
  `two_mul_coeff_tunnellSeries`, `coeff_tunnellSeries_eq_zero_iff`. `Siegel/TunnellCusps.lean` (5 Dec 2026):
  `tendsto_normSlashSq_tunnellEta₂`, `_₄`, `exists_normSlashSq_tunnellTheta₈_le`, `_₃₂_le`.
  `Siegel/PlusSpaceLevelConverse.lean` (5 Dec 2026): `cStar_eq_rootCount_mul`, `hasSum_cStar_div`,
  `toFun_eq_of_cStar_eq`, `coeff_fjMatrix_eq_cStar_div`.
  `Siegel/JacobiBoundIndex.lean`, `Siegel/PlusSpaceLevelCusps.lean` (5 Dec 2026): `norm_coef_le_index`,
  `tendsto_normSlashSq_cStar`, `tendsto_normSlashSq_fourierJacobi`.
  `Siegel/PlusSpaceLevelRank.lean`, `Siegel/PlusSpaceLevelImage.lean` (5 Dec 2026): `eq_zero_of_sum_phase4N`,
  `cpow_eq_gauss4N_mul_thetaAutomorphy`, `sum_phase4N_sDefect`, `hComp_two_S_add`, `cpow_half_mul_cpow_half_two`,
  `hComp_S`, `toJacobiForm`, `exists_jacobiForm_of_plusCuspFormLevel`, `toPlusCuspFormLevel_toJacobiForm_coeff`,
  `toJacobiForm_toPlusCuspFormLevel`. `Siegel/PlusSpaceLevelSqfree.lean` (5 Dec 2026): `eq_zero_of_sum_exp_coprime`,
  `exists_sq_one_of_sq_eq`, `eq_zero_of_sum_phase4N_sqfree`; with `rootCount_of_prime`,
  `toFun_eq_of_cStar_eq_of_disc`, `sDefect_congr`, `jcLevel_disc`, `toJacobiForm_toPlusCuspFormLevel_of_disc`.
  Even squarefree `N` (5 Dec 2026): `exists_sq_one_of_sq_eq_sqfree`, `rank_two_mul`, `gauss4N_one`,
  `cpow_half_mul_cpow_half_level`, `sDefect_add_shift_eq_zero`, `sDefect_eq_zero_two_mul`.
  Index four (5 Dec 2026): `Siegel/PlusSpaceComponents.lean` (`CompData`, `toJacobiForm`, `sDefectOf_neg_inv`,
  `sDefectOf_eq_zero`, `SepProperty`, `toFun_eq_of_cStar_eq_of_sep`), `Siegel/PlusSpaceFricke.lean` (`frickeComp`,
  `frickeComp_add_one`, `hasSum_frickeFamily`, `frickeComp_eq_qser`), `Siegel/PlusSpaceLevelFour.lean`
  (`sepProperty_four`, `exists_jacobiForm_of_plusCuspFormLevel_four`, `toJacobiForm_toPlusCuspFormLevel_four`).
  Kohnen's count (5 Dec 2026): `Siegel/JacobiDimEq.lean` (`jmul`, `hasSum_jmul`, `jmul_mem`, `jacobiPair`,
  `jacobiPair_injective`, `jacobiPair_bijective`, `finrank_jacobiCuspCoeffs`, `finrank_jacobiCuspCoeffs_eq_cuspForm`),
  `Siegel/KohnenPlusDimension.lean` (`discComp`, `discComp_sLaw`, `exists_jacobiForm_of_mem`,
  `mem_jacobiCuspCoeffs_iff_plus`, `finrank_plusCuspCoeffs`).
- **Statement.**
  - `HalfIntegralLaw L n χ f`: `f(γz) = χ(d) j(γ, z)^n f(z)` on `Γ₀(L)`, with `j` the theta multiplier. Weight is
    `n/2`. Exponents add and characters multiply; sums with the same `(L, n, χ)` stay; `L ∣ L′` passes to `Γ₀(L′)`.
  - Generators: `θ(mz)` is `(4m, 1, (m/·))`. An integral weight `k` form with character `χ` on `4 ∣ L` is
    `(L, 2k, χ·(−1/·)^k)`, since `j² = (−1/d)(cz + d)`. So every eta quotient of level `4 ∣ N` is a member,
    with character `∏_δ (δ/·)^{r_δ}`.
  - From Jacobi forms: for `φ ∈ J_{k,N}`, `k` even, `h = Σ c*(D)q^D` is `(4N, 2k − 1, 1)`. The torsion values
    `e(j²τ)φ(4Nτ, 2jτ)` are permuted by `Γ₀(4N)` through `j ↦ ja`, so their sum `P_N = hθ` has weight `k`.
  - Tunnell's forms: `θ(z)θ(2z)θ(8z)` is `(32, 3, 1)`, `θ(z)θ(2z)θ(32z)` is `(128, 3, 1)`, `η(8z)η(16z)θ(2z)` is
    `(128, 3, 1)` and `η(8z)η(16z)θ(4z)` is `(128, 3, (2/·))`. In the third, the eta part `(128, 2, (8/·)(16/·))`
    and `θ(2z)` combine: `(2·8·16/d) = (2⁸/d) = 1`.
- **Classical link.** Shimura (1973) for forms of weight `k/2` with character; Eichler–Zagier (1985) §5 for the
  theta decomposition at index `N`; Tunnell (1983) for the four forms at level 128 (in Koblitz's book, Ch. IV
  `[memory]`). Our links reaching classical results:
  - the level-`4N` law from `2N` torsion values of `φ` and the square law, with no Weil representation;
  - Tunnell's laws from the eta-quotient monoid (S69 `EtaCharMul`, `docs/ETA-MONOID.md`) and the theta monoid, joined by
    `j² = (−1/d)(cz + d)`.
  - Tunnell's forms are theta products, with no Sturm bound (Lean, 5 Dec 2026): `η(8τ)η(16τ) =
    (θ(τ) − θ(4τ))(θ(32τ) − θ(8τ)/2)` is Gauss's `ψ(x)P(x) = P(x²)²` times Gauss's `P(x)² = P(x²)φ(−x)`, at
    `x = q⁸`. The weight-one form of level 128 is then the signed binary theta series
    `½Σ_{x odd, y} (−1)^y q^{x² + 8y²}`. Tunnell's counts follow: for odd `n`, `2cₙ = 2·#{x² + 2my² + 32z² = n} −
    #{x² + 2my² + 8z² = n}`.
  - Calibration (exact integers): the Shimura lift (`t = 1`) of `η(8z)η(16z)θ(2z)` is `η(4z)²η(8z)²` for `n < 40`.
    That is S54's form of `E_i: y² = x³ − x`, so Tunnell's form sits over our level-32 CM triangle. The lift
    formula is from memory.
  - Tunnell's cusp conditions from the eta monoid (Lean, 5 Dec 2026). The square of each form is an eta quotient of
    weight 3, by `θ(mz) = η(2mz)⁵/(η(mz)²η(4mz)²)`. The two forms with `η(8z)η(16z)` square to cusp forms on `Γ₁(128)`,
    and the ternary thetas square to holomorphic forms. Since `‖g(γz)‖²/|cz + d|³ = |(g²|₃γ)(z)|`, the conditions in
    weight `3/2` need no square root of `cz + d`.
  - `h` determines `φ` at prime index (Lean, 5 Dec 2026). For `N = 1` or prime, the square roots of a residue mod
    `4N` are `±μ` mod `2N`, and `c(n, −r) = c(n, r)` in even weight. So `c*(4Nn − r²) = m(r)c(n, r)` with
    `m(r) ∈ {1, 2}`, and `φ` is rebuilt from `h` by dividing. This reaches Eichler–Zagier's injectivity at prime
    index (§5 `[memory]`) with no Weil representation.
  - `h` vanishes at every cusp of `Γ₀(4N)` (Lean, 5 Dec 2026), for every `N ≥ 1`. Hecke's bound at index `N` is
    index one's with `N` in the exponent: `4N(n + rα + Nα²) = (2Nα + r)² + (4Nn − r²)`. Then `c*(D)` is a sum of `2N`
    coefficients of discriminant `D`, and stage 2's strip argument runs with period `4N`. This reaches
    Eichler–Zagier's Theorem 5.4 for cusp forms at every index, the image's cusp condition `[memory]`.
  - The image at prime index (Lean, 5 Dec 2026): `J^cusp_{k,N} ≅ S⁺_{k−½}(Γ₀(4N))` for every prime `N` and even
    `k ≥ 4`. This reaches Eichler–Zagier's Theorem 5.6 there, proved in the book by dimension formulas; the
    `Γ₀(4N)` argument for odd `N` is C. H. Kim (2006) and Cho–Choie (arXiv:1002.1528, §3, Lemma 4 with Ramanujan
    sums). Our route: the Gauss-sum constant is read off from `θ` (its index-`N` decomposition, Poisson, and
    `θ ≠ 0`), so no Gauss sum is evaluated; the rank lemma counts square classes mod `N` with one missing relation
    supplied by a nonsquare. At `N = 2` the rank lemma is false and the `T`-laws supply the missing `S`-law of
    `h₀ + h₂`, through `TST⁻¹ ∈ Γ⁰(2)` and a branch identity for `(−4iτ)^{1/2}`. We have not checked whether Kim or
    Cho–Choie treat `N = 2`.
  - The image at squarefree index (Lean, 5 Dec 2026; odd `N` first, then even): `J^{W,cusp}_{k,N} ≅ S⁺_{k−½}(Γ₀(4N))`, `W` the forms with
    discriminant-only coefficients (for squarefree `N`, the forms fixed by the involutions `W_d`, `d ‖ N`, of
    Eichler–Zagier §5 and Skoruppa–Zagier (1988) `[memory]`). We have not located this exact statement in the
    literature; it sits beside Skoruppa–Zagier's `J_{k,m} ≅ M⁻_{2k−2}(m)` and Kohnen's plus space at level `4N`
    (1982), whose plus condition is only at `2` `[memory, not source-checked]`. Our links: the rank lemma at
    squarefree `N` is the prime case over each prime factor, done by induction with the same missing-relation
    trick (no tensor products, no Ramanujan sums); the defect is a class function because square roots mod `4N`
    differ by a unit `ε` with `ε² ≡ 1`, which is the Atkin–Lehner involution `W_a`, `a = gcd(μ' − μ, N)`. At
    `N = 2M` the relations leave the `N = 2` gap, `X(μ + N) = X(μ)` on even `μ`, and the `N = 2` `T`-trick closes
    it with the Gauss sum over odd residues as the only new input. Exact numerics show the isomorphism also at
    `N = 4, 8, 9, 12` (not squarefree; `N = 4` now in Lean, below).
  - The image at index four (Lean, 5 Dec 2026): `J^cusp_{k,4} ≅ S⁺_{k−½}(Γ₀(16))`, the first non-squarefree case
    of Eichler–Zagier's Theorem 5.6 `[memory]`. The class `{0, 4}` of `μ² mod 16` holds two `±`-orbits, and `h`
    sees only `F₀ + F₄`. Our links: `F₀` is read off from `h` through the Fricke involution `τ ↦ −1/4Nτ` of
    `Γ₀(4N)` (classical as an operator on half-integral weight forms, Kohnen 1982 `[memory, not source-checked]`),
    as `F₀(σ) = h(−1/4Nσ)/(2N·C(σ))`; and the `S`-law is proved by an `S²` argument: the defect of any even family
    satisfies `X(−1/σ) = −C(−1/σ)·SX(σ)`, so vanishing class sums of `X` at `σ` and `−1/σ` force vanishing class
    sums of `SX`, and a finite separation property of `ℤ/2N` (`SepProperty N`, proved at `N = 4`; by scratch float checks
    true at the prime powers `8, 9, 16, 25, 27`, false at `36` even on `W`-invariant vectors) gives `X = 0`. Under `SepProperty N`, `φ ↦ h` is injective on all of `J^cusp_{k,N}`.
  - The quadratic Gauss sum (Lean, 5 Dec 2026): `Σ_{μ mod 2N} e(μ²/4N) = (1 + i)√N`, which is Gauss's
    `Σ_{n mod c} e(n²/c) = (1 + i)√c` for `4 ∣ c` (Gauss 1805, the sign included) `[memory]`. Our link: it is read
    off from Shimura's theta multiplier `ε_d⁻¹(c/d)√(cz + d)` (TauCeti, from eta quotients) at
    `γ = (−1 0; 4N −1)` and `τ = i`, through our identity `(−2Niτ)^{1/2} = gauss(−a)·j` from `θ`'s index-`N`
    decomposition. Theta-function proofs of the sign go back to Cauchy and Kronecker `[memory, not source-checked]`;
    here the sign comes from the multiplier's `ε_{−1} = i` and `√i = e(1/8)`.
  - Kohnen's count (Lean, 5 Dec 2026): `dim S⁺_{k−½}(Γ₀(4)) = dim J^cusp_{k,1} = dim S_{2k−2}(SL₂(ℤ))` for even `k`,
    and `J^cusp_{k,1} = M_{k−12}φ_{12,1} ⊕ M_{k−10}φ_{10,1}`. These are Eichler–Zagier's Theorem 3.5 and §9, and the
    dimension part of Kohnen (1980), `M⁺_{k+½}(Γ₀(4)) ≅ M_{2k}` as Hecke modules `[memory]`. Our links: injectivity
    of `(g, g′) ↦ gφ₁₂ + g′φ₁₀` by the Taylor coefficients `χ₀`, `χ₂` at `z = 0` with a leading-term induction
    (`χ₀(φ₁₀) = 0` because `ϑ(τ, 0) = 0`); the upper bound from our own coefficient argument (`JacobiDimBound`); the
    plus space reached through theta components. The Hecke equivariance and Shimura's correspondence of eigenvalues
    are not formalised (GENUS-TWO-GOALS stage 5 (b), (c)).
- **Could parallel.**
  - The monoid is the half-integral analogue of the eta monoid (key fact, 1 Dec 2026). Integral weight is the
    sub-monoid of even `n`. The square law is the map `n ↦ n + 2` given by multiplying by `θ²`, which is
    `(4, 2, (−1/·))`.
  - `η(4z)η(8z)` is the weight-one form at `z/2`, so S54's `η(4z)²η(8z)²` is its square: the sign-weighted
    quaternary theta series `¼Σ (−1)^{y+y′} q^{(x² + x′² + 8y² + 8y′²)/2}`, `x, x′` odd. This follows from the Lean
    identity by `τ ↦ τ/2`; it is not stated in Lean, and not checked against the literature.
  - Gross's ternary forms for level 37 (HODGE-STATUS J) are `(148, 3, 1)` members once a general ternary theta law
    is proved (Poisson in three variables; `K12ThetaConst` has genus-`g` Poisson). The `h` of a Jacobi form of
    weight 2 and index 37 would be a member too (Gross–Kohnen–Zagier).
  - The `2N` torsion points `jτ′/2N` are the `ℤ/2N` of the index-`N` lattice `⟨2N⟩`. Injectivity at prime `N` needed
    only `±μ`. At odd prime `N` the image is the Weil representation of `ℤ/2N`, as `ℤ/2` was at index 1 (1.42): the
    `S`-matrix `(−2Niτ)^{−1/2}·e(μν/2N)` of `(h_μ)` is dual to the twisted `S`-law of `(θ_μ)`. We never built the
    representation; `Γ₀(4N)` and the rank lemma forced the `S`-matrix. At `N = 2` the relations from `Γ₀(8)` leave
    `μ = 0` and `μ = 2` unseparated, and the `T`-matrix `diag(e(−μ²/8))` separates them: this is the representation
    used once, through `TST⁻¹ ∈ Γ⁰(2)`. The 2-part of the discriminant group needs `T` as well as `Γ₀`. At
    `N = 2M` the same single use of `T` suffices: the odd part rides along inside one Gauss sum.
  - Account: `docs/GENUS-TWO-GOALS.md` §4, P2 stage 4.

### 1.44 Stable lattices as approximate common fixed points: the defect quadratic (5 Dec 2026)

- **Status.** Lean, standard axioms. `S73/RibetWalk.lean`: `defect`, `defect_eq_zero_iff`, `Good`,
  `walkRep`, `good_succ`, `pow_dvd_of_good`, `ribet_lemma`, `ribet_lemma_swap`, `ribet_lemma_both`,
  `ribet_lemma_of_span_eq_top`, `exists_triangular`, `ribet_lemma_of_stable_line`, `resSplit_iff`,
  `principal_ribet` (S73-PLAN §7.7).
- **Statement.**
  - For `M = (a b; c d)`, `Q_M(Y) = b + Y(a − d) − cY²` vanishes iff `(Y, 1)` is an eigenvector, iff
    `Y` is a fixed point of `Y ↦ (aY + b)/(cY + d)`. It is linear in `M`, and `Q_{E₀₁} = 1`.
  - The lattice spanned by `ϖⁿe₀` and `Ye₀ + e₁` is `ρ(G)`-stable iff `ϖⁿ ∣ Q_g(Y)` for every `g`. So the
    stable lattices along a ray of the tree are the common fixed points of `ρ(G)` on `ℙ¹`, known to
    precision `ϖⁿ`.
  - A split reduction lets the approximation go one step deeper. A nonzero `b` with `b·E₀₁` in the span
    bounds the depth by `v(b)`, because `Q` vanishes to order `n` on the whole span. Ribet's lemma
    follows, with no condition on the residual characters.
- **Classical link.** Ribet, Invent. Math. 34 (1976), Prop. 2.1 (distinct characters; in TauCeti).
  Bellaïche, Rend. Sem. Mat. Univ. Padova 109 (2003), 45–62 (any `n`, via the Bruhat–Tits building).
  Serre, *Trees*, for the tree. Our link reaching the classical result: the walk is carried by one
  quadratic per group element, and the bound comes from linearity of `Q` in the matrix, not from
  compactness or completeness.
- **Could parallel.**
  - `Q_g` is the Möbius fixed-point equation. The same equation over `ℍ` gives the fixed points of
    elliptic and hyperbolic elements (S30, S56 orbifold points). Over `ℚ_p` its approximate roots are
    the tree's ends.
  - In genus two (`Sp(4)`, S41/S42), the analogue for Lagrangian lattices uses the fixed-point
    equation of `Z ↦ (AZ + B)(CZ + D)⁻¹`. Done in Lean: 1.45.

### 1.45 The matrix Riccati defect: Ribet's walk for the Siegel parabolic (5 Dec 2026)

- **Status.** Lean, standard axioms. `S73/SiegelWalk.lean`: `riccati`, `riccati_eq_zero_iff`,
  `block_ribet`, `latMat_symplectic`, `symplectic_of_conj`, `transpose_solves`, `symplectic_step`,
  `siegel_ribet`, `siegel_ribet_of_span_eq_top`, `siegel_ribet_witness` (S73-PLAN §7.8).
- **Statement.**
  - For `M = (A B; C D)`, `R_M(Y) = B + AY − YD − YCY` vanishes iff the graph of `Y` is `M`-stable,
    iff `Y` is a fixed point of Siegel's `Z ↦ (AZ + B)(CZ + D)⁻¹`. It is linear in `M`, and
    `R_{(0 E; 0 0)} = E`. This is 1.44's defect quadratic with matrices in place of numbers.
  - The lattice of `(ϖᵉ Y; 0 1)` is stable iff `ϖᵉ` divides every `R_g(Y)`. A split reduction (a
    Sylvester equation) lets the approximation go one step deeper. A nonzero `b` with
    `b·(0 E; 0 0)` in the span bounds the depth.
  - In `GSp₂ₗ` the lattice is self-dual up to `ϖᵉ` iff `Y` is symmetric. Transposition of the
    Sylvester equation is the symplectic orthogonal of a complement. With `2 ≠ 0` a complement can
    be averaged to a Lagrangian one, so the walk stays among symmetric `Y`. It stops at a non-split
    extension with the same Lagrangian sub and the same similitude factor.
- **Classical link.**
  - Siegel, *Symplectic geometry*, Amer. J. Math. 65 (1943): Lagrangian graphs and the Möbius
    action.
  - Bellaïche (2003): `GLₙ` through the building.
  - Sudarshan, arXiv:2610.19434 (abstract read): `GSp₂ₙ(ℤ_p)`, `p` odd, extension graphs through the
    building of `GSp₂ₙ(ℚ_p)`.
  - Our link reaching the classical result: one matrix Riccati equation per group element carries
    the walk. The symplectic condition enters only through `Yᵀ = Y` and the transpose symmetry of
    the residual Sylvester equation.
- **Could parallel.**
  - Over `ℍ₂` the same equation gives the fixed points of `Sp₄(ℤ)` elements, and so the orbifold
    points of the Siegel threefold (S41, S58). Over `ℚ_p` its approximate solutions are the ends of
    the building seen from one apartment.
  - The Klingen parabolic (`1 + 2 + 1`, Saito–Kurokawa shape): done in 1.46. It needs no third
    block: the walk for the line is the two-block walk, and its lattices are paramodular.
  - The Lagrangian Plücker points of the key fact "genus two is orthogonal" (S41
    `SymplecticOrthogonal`, S42 `WeightTwoPlucker`) are, on the open cell, the graphs with `Y = Yᵀ`.

### 1.46 Ribet's walk for an isotropic line runs through paramodular lattices (5 Dec 2026)

- **Status.** Lean, standard axioms. `S73/KlingenWalk.lean`: `latMat_gram`, `corr_gram`,
  `paraLat_gram`, `para_shape`, `resSplit_iff_decouple`, `klingen_ribet`,
  `klingen_ribet_of_span_eq_top`, `klingen_ribet_witness_genusTwo` (S73-PLAN §7.9).
- **Statement.**
  - For a symplectic form `(0 E; −Eᵀ J₁)` adapted to an isotropic line `L`, the walk lattice
    `(ϖᵉ Y; 0 1)` of 1.45 has Gram matrix `(0 ϖᵉE; −ϖᵉEᵀ J₁ + YᵀE − EᵀY)`.
  - For a line, a unipotent change of basis fixing `E` removes `YᵀE − EᵀY`, for **every** `Y`. So the
    lattice is `ϖᵉL ⊕ M₀ ⊕ L′`, paramodular of level `ϖᵉ`. Here `L′` is the orthogonal of the
    approximate complement, always isotropic since it is a line.
  - So Ribet's lemma for the Klingen parabolic holds with no `2 ≠ 0` and no condition on `Y`. It
    ends at a paramodular lattice with the same multiplier and non-split reduction.
  - For `e ≥ 1` the reduced form is degenerate with stable radical `⟨e₀, e_∞⟩`. The reduction is then
    `(χ₁ a b; 0 ρ₂ 0; 0 0 χ₃)`, and **`a` or `b` is non-split** (the Sylvester equation decouples).
- **Classical link.**
  - Paramodular groups: Roberts–Schmidt, LNM 1918 (2007). The entry pattern was compared, the book
    not re-read.
  - Saito–Kurokawa congruences and Bloch–Kato classes: Brown, Compositio 143 (2007) (abstract read).
  - Klingen–Eisenstein congruences and adjoint Selmer groups: Urban, Duke 106 (2001) (abstract read).
  - The dual group swaps the Siegel and Klingen parabolics. So the automorphic Klingen family meets
    the Galois Siegel shape (1.45), and Saito–Kurokawa lifts meet the Galois Klingen shape (this
    entry).
  - Our link reaching the classical result: the walk of 1.45, read for a line, already is the
    Klingen walk. The symplectic structure only identifies its lattices: a hyperplane's orthogonal
    is a line, and every line is isotropic.
- **Could parallel.**
  - DPRT's Harder-type congruences of S73 §7.4–§7.5 (`λ_F(p) ≡ a_p(g) + p + p⁴ (mod 13)` for a
    paramodular `F`) have the Galois Klingen shape `ε ⊕ ρ_g ⊕ ε⁴`. The corner class `b` is then of
    the rank-one type of 1.44 (twisted `1 ⊕ χ̄³`), and `a` is the Harder/Bloch–Kato class.
  - The automorphic paramodular level of `F` and the Galois-side paramodular lattice are different
    objects; their relation is not claimed.
  - A general isotropic `r`-plane interpolates between 1.46 (`r = 1`) and 1.45 (`r = l`): done in
    1.47. The condition on `Y` is `z − zᵀ = xJ₀⁻¹xᵀ`, and averaging and `2 ≠ 0` return.

### 1.47 Ribet's walk for an isotropic plane: the coisotropy defect (5 Dec 2026)

- **Status.** Lean, standard axioms. `S73/IsotropicWalk.lean`: `paraLat_gram_iff`, `coiso_step`,
  `para_rel`, `corner_solves`, `iso_step`, `isotropic_ribet`, `isotropic_ribet_of_span_eq_top`,
  `isotropic_ribet_witness_genusThree` (S73-PLAN §7.10).
- **Statement.**
  - For the parabolic of an isotropic plane `L` of rank `r`, the walk lattice of 1.45, corrected
    as in 1.46, has Gram matrix `(0 ϖᵉE; −ϖᵉEᵀ (J₀ 0; 0 −coiso Y))`. The **coisotropy defect**
    `coiso Y = z − zᵀ − xJ₀⁻¹xᵀ` is one `r × r` alternating matrix. The lattice has polarisation
    type `(1, …, 1, ϖᵉ, …, ϖᵉ)` iff the defect vanishes.
  - One rule covers all three cases: the defect is identically `0` for a line (1.46), and is
    `z − zᵀ` when `W = ∅` (1.45).
  - A step moves the defect by `ϖᵉ(ζ − ζᵀ − ϖᵉξJ₀⁻¹ξᵀ)`, and a corner lemma (the plane form of
    `transpose_solves`) lets averaging keep it at `0`. So Ribet's lemma holds for every isotropic
    plane when `2 ≠ 0`, with the same multiplier and non-split reduction.
  - For `e ≥ 1` the middle does not reach `L′`, the corner extension obeys the Siegel relation
    `b̄ᵀδ̄ = δ̄ᵀb̄`, and the non-split class decouples into middle or corner.
- **Classical link.**
  - For `e = 1` the lattices are the vertex lattices `ϖΛ^∨ ⊂ Λ ⊂ Λ^∨` of the building of `Sp₂ₗ`,
    and `r` is the vertex type (standard; not re-read).
  - Sudarshan, arXiv:2610.19434 (abstract read): paths in the building for `GSp₂ₙ(ℤ_p)`,
    residually multiplicity-free. Bellaïche–Chenevier, Astérisque 324 (2009): generalized matrix
    algebras, including the polarised setting (not re-read).
  - Our link reaching the classical result: the defect `coiso` unifies the self-duality condition
    of 1.45 (symmetric `Y`) and the automatic paramodularity of 1.46 as one alternating `r × r`
    matrix.
- **Could parallel.**
  - Tate modules of abelian varieties with a stable isotropic subspace modulo `p`. In that reading
    the lattice is an isogenous abelian variety with polarisation of `p`-type
    `(1^{l−r}, (pᵉ)^r)`. Not formalised.
  - For `l ≥ 3`, Siegel forms give `GSpin₂ₗ₊₁`-valued representations, so the symplectic shape
    belongs to abelian varieties and to `SO₂ₗ₊₁`-forms, not to Siegel forms.

### 1.48 Ribet's walk for an isotropic plane in characteristic 2: coisotropic splitting (5 Dec 2026)

- **Status.** Lean, standard axioms. `S73/CoisoWalk.lean`: `inv_diag_of_alt`,
  `upperPart_sub_transpose`, `co_step`, `exists_good_not`, `isotropic_ribet_co`,
  `isotropic_ribet_co_witness_genusThree` (S73-PLAN §7.12); `S73/SiegelCharTwo.lean`:
  `exFun_symplectic`, `exRep_not_symSplit`, `exRep_symSplit`, `siegel_charTwo_padic`;
  `S73/OddOrder.lean`: `exists_equivariant_sub_transpose`, `resSplitCo_of_resSplit`,
  `isotropic_ribet_of_card`, `isotropic_ribet_of_odd`, `isotropic_ribet_of_card_witness_genusThree`
  (§7.13). The walk also keeps the reductions on the plane, the middle and the dual plane
  (`isotropic_ribet_keeps`, §7.11).
- **Statement.**
  - The walk of 1.47 needs `½` only to make a residual stable complement coisotropic. The lift
    needs none: the alternating defect, which is `0` modulo `ϖ`, is `U − Uᵀ` for its strictly
    upper part `U`.
  - In every residue characteristic the walk ends at a lattice of the same type with **no
    coisotropic stable complement** to the plane. For `e ≥ 1`, the middle link is non-split or
    the corner has **no symmetric splitting**.
  - In characteristic 2 this is weaker than "non-split", and the walk cannot give more. In Lean
    (`S73/SiegelCharTwo.lean`), a representation of `GL₂(O)` in `GSp₄(O)` with multiplier `det`,
    `σ(A) = (A, E₁₂adj(A)ᵀ − AE₁₂; 0, adj(A)ᵀ)`, splits in every characteristic. It has a
    symmetric splitting iff `2 ≠ 0` in `k` (`exRep_not_symSplit`, `exRep_symSplit`, over `ℤ₂`:
    `siegel_charTwo_padic`).
  - **The odd-order criterion.** If the residual action on the plane, with the multiplier,
    factors through a finite group `Γ` of order invertible in `k` (odd order when `2 = 0`), the
    final lattice is **non-split** (`isotropic_ribet_of_card`). The two stable complements
    `(ξ ζ)` and `(ξ ζᵀ + ϖ̄ᵉq)` differ by an alternating `Δ` with `ᾱΔᾱᵀ = ν̄Δ`. Averaging the
    strictly upper part of `Δ` over `Γ`, twisted by `μ⁻¹`, gives `Y` with `Y − Yᵀ = Δ`, and
    `(ξ ζ − Y)` is coisotropic. Only the plane and the multiplier enter `Γ`. For a line,
    `Δ` is `1 × 1` and so `0`, which is why the Klingen walk needs no condition on `2`.
  - **Corollaries (§7.14).** Galois form (`isotropic_ribet_galois`: finite `k`,
    `p ∤ |image of plane and multiplier|`); a diagonal plane (`isotropic_ribet_diagonal`) or a
    plane that is a line over a finite field `k'` (`isotropic_ribet_field`, a nonsplit Cartan)
    needs no condition at all. Tori have order prime to `p`.
  - **Link with the `ℚ(ζ₁₂)` table.** `χ₋₄(ℓ)`, `χ₋₃(ℓ)` decide split / inert / ramified, hence
    whether a CM plane action is a torus. At `ℓ = 2`, `E_ρ[2]` has image `GL₂(𝔽₂) ≅ S₃` over `ℚ`
    (the §7.12 group), and `𝔽₄ˣ ≅ C₃` over the `χ₋₃` field `ℚ(√−3)`, where the full conclusion
    returns. In Lean (`S73/RhoTwoTorsion.lean`, §7.15): `card_gal_twoCubic` (`6`),
    `card_gal_twoCubic_K3` (`3`), `gal_K3_root` (Galois acts by one cube root of unity), `add_cm`
    (`[η]` has matrix `c = [[0, 1], [1, 1]]` on `E_ρ[2]`), and `isotropic_ribet_cm_two`: a plane
    action commuting with `c` in characteristic `2` gives non-split, since the commutant `k[c]`
    and `kˣ` have no involutions. The sign character of `S₃` is `χ₋₃` (discriminant `−27/16`),
    so the obstruction at `2` is the table's own row.
- **Classical link.** The obstruction is the cokernel of `Δ ↦ Δ − Δᵀ` on equivariant tensors. The
  docstring of TauCeti's
  `finrank_symmetricInvariantForms_add_finrank_alternatingInvariantForms_of_invertible` states that
  this map is onto when `|G|` is invertible in `k`, in every characteristic, by averaging (TauCeti's
  `Representation.exists_mem_invariantForms_sub_flip_eq`, Maschke's argument). So the obstruction
  needs an image of even order. Our link reaching the classical fact: the walk's continuation
  condition is that surjectivity, applied to the corner extension. `OddOrder.lean` proves the
  version twisted by the multiplier, for matrices, without `½`.
- **Could parallel.** Polarised `2`-adic Galois representations (abelian varieties at `p = 2`),
  where symmetric versus alternating is the usual characteristic-2 subtlety of quadratic and
  symplectic forms. Not formalised.

### 1.49 The lattice flow: every streamline a trefoil except two, and those two are `E_i` and `E_ρ` (5 Dec 2026)

- **Status.** Lean, standard axioms. `S73/HopfFlow.lean` (S73-PLAN §8): `hopf_eq_iff`,
  `trefoil_fibre`, `disc_orbit`, `exists_disc_point`, `disc_one_orbit`, `stab_generic`,
  `stab_w_zero`, `stab_z_zero`, `E₄_E₆_smul`, `lattice_I_exceptional`, `lattice_ρ_exceptional`,
  `steady_euler`, `hasDerivAt_flow`, `flow_two_three`, `hopf_flow_one_one`, `rot_one_one_rot`.
  It builds on `Orbifold/WeightedHopf.lean` (17 Nov 2026).
- **Statement.**
  - **The flow.** Rotating a lattice acts on `(E₄, E₆)` as the `(2, 3)` action
    `(z, w) ↦ (c²z, c³w)` after `c ↦ c²`. This is the flow of the rotation
    `X_{2,3}(z, w) = (2iz, 3iw)` of `ℂ² = ℝ⁴`, an exact steady Euler flow with pressure
    `½|X|²`.
  - **Generic streamlines.** On `S³` they are the level sets of `(|z|, |w|, z³w̄²)`: trefoils.
  - **The cusp.** The cusp `Δ = 0`, i.e. `z³ = w²`, is one of them.
  - **The two exceptional streamlines** are `w = 0` (stabiliser of order 2) and `z = 0`
    (stabiliser of order 3). They hold the lattices of `i` (`E₆(i) = 0`) and `ρ` (`E₄(ρ) = 0`),
    the curves `E_i` and `E_ρ`. The quotient is the orbifold with cone points of orders 2 and 3.
  - **The Hopf case.** With weights `(1, 1)` the field `X_{1,1}` is the Hopf field, with unit
    length on `S³`. Its streamlines are the Hopf fibres, exactly the circles (`hopf_eq_iff`), and
    they are geodesics (`X(Xv) = −v`).
- **Classical link.** Milnor (after Quillen): `SL(2, ℤ)\SL(2, ℝ) ≅ S³ ∖ trefoil`, the Seifert
  fibration with exceptional fibres of orders 2 and 3. Ghys (ICM 2006): the periodic orbits of the
  modular geodesic flow are Lorenz knots, linking the trefoil by Rademacher's function. Our links
  reaching these:
  - the exceptional fibres are identified with the zeros `E₆(i) = 0` and `E₄(ρ) = 0`, i.e. with
    the corpus's two CM curves;
  - the cusp orbit is identified as one orbit by the invariant `z³w̄²`;
  - the whole fibration is realised as an exact Euler flow.
- **Could parallel.**
  - Rademacher's `Φ` is in the corpus (`S54/Rademacher.lean`), so Ghys's linking numbers are one
    step away. The Lorenz system is a Galerkin truncation of convection, and that is the bridge
    to the flow probe.
  - Braided structures on graded spaces are quadratic forms (Joyal–Street). The parity of S49 is
    `q = −1` on `ℤ/2`, and lattice discriminant forms carry the theta transformation as their
    `S`, `T` (S73-PLAN §8.3).

### 1.50 The Ribet class: a non-split lattice is a cocycle, cut out by `ρ` modulo `ϖ · det P` (5 Dec 2026)

- **Status.** Lean, standard axioms (S74, `docs/S74-GALOIS-SELMER.md`).
  - `GaloisSelmer/RibetClass.lean`: `charRep`, `extChar`, `extCharSwap`, `extFun`, `extFun_mem_cocycles₁`,
    `extFun_mem_coboundaries₁_iff`, `H1π_extCocycle_eq_zero_iff`, `ribet_class`, `ribet_class_swap`, `ribet_class_both`,
    `dvd_sub_of_conj`, `extFun_eq_of_dvd`, `conj_eq_one`, `extFun_mul_of_eq_one`, `congrSubgroup`,
    `extFun_mul_of_mem_congrSubgroup`, `isLocallyConstant_extFun`.
  - `GaloisSelmer/RibetUnramified.lean`: `descend`, `galRepS`, `ribet_class_unramifiedOutside`,
    `trivial_on_inertiaOutside_of_local`.
  - At `q ∣ N` (5 Dec 2026): `GaloisSelmer/RibetLocal.lean` (`law_conj`, `law_eq_zero_of_frob`,
    `res_diag_eq_one_of_unipotent`, `ribet_class_unramified_at`) and `GaloisSelmer/RibetLocalGalois.lean`
    (`map_frob_conj_eq_pow`, `ribet_class_unramified_at_place`, `examples_at_level`, `ribet_class_unramified_outside_and_at`).
  - Locally trivial iff unramified (5 Dec 2026): `GaloisSelmer/RibetLocalTrivial.lean` (`lawKernel`,
    `law_vanish_inertia_iff_coboundary`, `resCocycle`, `ribet_class_res_eq_zero_iff_unramified`,
    `ribet_class_res_eq_zero_at_place`, `not_dvd_bernoulli_four_num`).
  - At `ℓ` (5 Dec 2026): `GaloisSelmer/RibetOrdinary.lean` (`exists_eq_pow_smul_primitive`, `resSplit_of_eigenvector`,
    `ribet_class_res_eq_zero_of_eigenline`), `GaloisSelmer/OrdinaryExamples.lean` (`five_four_ordinary`,
    `eleven_four_ordinary`), `GaloisSelmer/FLSplit.lean` (`exists_comp_eq_id_of_ker_le_fil`, `not_exists_comp_eq_id_peu`).
  - The FL functor in rank one (5 Dec 2026): `GaloisSelmer/FLRankOne.lean` (`flPeriod`, `flPeriodHom`, `homRankOneEquiv`,
    `IsTamePeriod.mem_rankOne_iff`, `hom_rankOne_inertia`, `hom_rankOne_frob`, `hom_rankOne_eq_smul`,
    `isTamePeriod_adjoinRoot`, `flRankOne_adjoinRoot`, `exists_hom_rankOne_zmod`).
  - Continuous cohomology (5 Dec 2026): `GaloisSelmer/RibetContinuous.lean` (`CharMod`, `continuousSMul_charMod`,
    `extFun_mem_Z1`, `H1pi_contExtCocycle_eq_zero_iff`, `isOpen_congrSubgroup_galRepS`, `ribet_class_continuous`,
    `ribet_class_continuous_inflation`, `finite_H1_charMod`, `ribet_class_continuous_finite`).
  - The Selmer subgroup (5 Dec 2026): `GaloisSelmer/Selmer.lean` (`charLocalRes`, `selmerH1`, `unramifiedH1_charMod_eq_bot`,
    `charLocalRes_mem_unramifiedH1_of_not_mem`, `HasOrdinaryLine`, `FrobCriterion`, `resSplit_comp_of_hasOrdinaryLine`,
    `resSplit_comp_of_frobCriterion`, `ribet_class_selmer`, `ribet_class_mem_selmerH1`, `finite_selmerH1_galoisGroupS`).
  - Exact Selmer orders (5 Dec 2026): `GaloisSelmer/Herbrand.lean` (`stickelbergerScalar`,
    `eq_zero_of_stickelbergerScalar_ne_zero`, `cyclotomic13_eigen_eq_zero`, `cyclotomic61_eigen_eq_zero`),
    `GaloisSelmer/ClassArtin.lean` (`classArtin`, `classArtin_mk0_smul`, `cocycle_eq_zero_of_classGroup_eigen`),
    `GaloisSelmer/HerbrandSelmer.lean` (`cocycleField`, `isAdmissibleModulus_one_of_locallyTrivial`,
    `H1_eq_zero_of_locallyTrivial`, `natCard_selmerH1_le_of_herbrand`, `natCard_selmerH1_le_cycloPow`,
    `natCard_selmerH1_five_four_three`, `_five_four_nine`, `_eleven_four_three`, `_eleven_four_fiftySeven`).
  - The join (5 Dec 2026): `GaloisSelmer/RibetSelmerOrder.lean` (`diag_eq_or_eq_of_trace_det`, `ribet_natCard_H1_eq`,
    `ribet_natCard_selmerH1_eq`, `natCard_H1_five_four_three_le`, `natCard_H1_five_four_nine_le`, `ribet_five_four`,
    `ribet_eleven_four` and siblings; cab2f7c, 896ed30).
- **Statement.**
  - For `σ` with reduction `(ā b̄; 0 d̄)`, `b̄(gh) = ā(g)b̄(h) + b̄(g)d̄(h)`, so `c = b̄/d̄` is a 1-cocycle of `k(ā/d̄)`. It is a
    coboundary `ψx − x` exactly when `b̄ = −x(d̄ − ā)`, which is S73's `ResSplit` (1.44).
  - So Ribet's walk produces a nonzero class in `H¹(G, k(ā/d̄))`, and the swapped walk one in `H¹(G, k(d̄/ā))`.
  - The class of the lattice `P O²` depends on `ρ` only modulo `ϖ · det P`. From `det P·σ = adj P·ρ·P`, a congruence of `ρ`
    modulo `ϖ det P` is a congruence of `σ` modulo `ϖ`.
  - Hence three conditions come from one lemma: it vanishes where `ρ` is trivial (unramified outside `S`); it lives on `G_{K,S}`
    (TauCeti's `inertiaOutsideSubgroup` is the kernel of `G_K → G_{K,S}`); it is locally constant when the congruence
    subgroup is open.
  - So the class is a continuous class of `G_{K,S}` with values in the discrete `k(ā/d̄)`, nonzero. Continuity changes
    neither cocycles nor coboundaries in degree one, only which functions are allowed. It therefore sits in a finite group
    when `S` and `k` are finite (TauCeti's `finite_H1_galoisGroupS`, Hermite).
  - At a prime of the level where `ρ` is tame and unipotent on inertia, the cocycle restricted to inertia is additive, and
    Frobenius acts on it by `ψ(F)` (cocycle identity) and by `q` (tame relation). So it vanishes unless `ψ(Frob_q) = q`.
    For `1 ⊕ χ̄^{k−1}` at prime level `q`, with `ψ = χ̄^{−(k−1)}`, the exceptional case `q^{−(k−1)} = q` is `q^k ≡ 1`. That is
    Billerey–Menares' condition for the congruence to exist at level `q`.
  - When `ψ(Frob_q) ≠ 1`, `H¹_ur(G_q, k(ψ)) = 0`: a cocycle vanishing on inertia is `d x` with `x = c(F)/(ψ(F) − 1)` on
    `⟨F⟩ ⊔ I`, hence on its closure, which is `G_q`. So the restriction to `G_q` is zero iff the class is unramified at `q`.
  - With Fontaine–Laffaille at `ℓ` and Herbrand's theorem (cited), the `χ̄^{1−k}` class unramified at `q` would give
    `A(ω^{1−k}) ≠ 0`, so `ℓ ∣ B_k`. Hence: if `q^k ≢ 1` then `ℓ ∣ B_k`. With local matching at `q` this is the necessity half
    of Billerey–Menares' theorem, by Ribet's 1976 argument at prime level (`docs/S74-GALOIS-SELMER.md` §3a). For `k = 4`,
    `ℓ ∤ B₄`, so the `χ̄⁻³` class of `5.4.a.a` mod 13 and `11.4.a.a` mod 61 is ramified at `q`.
  - At `ℓ`, two eigenlines split the reduction: an eigenvector of `σ̄ = (ā b̄; 0 d̄)` off the sub line forces
    `b̄ = x(d̄ − ā)`. The ordinary line of `ρ` (inertia by `χ^{k−1}`) is carried to the walk's lattice by `adj P`. On the
    Fontaine–Laffaille side the same asymmetry is a jump count: an extension whose kernel has all jumps above the quotient's
    splits (the defect lands where `φ^b = ϖφ^{b+1}` vanishes), and the other orientation carries the peu ramifié line.
  - The period object of that functor, mod `p`, is ring theory: on an `𝔽_p`-algebra with `π^{p−1} = 0`, `Fil^i = π^i R`
    and `φ_i(π^i y) = (−1)^i π^i y^p` (that is `p^{−i}φ` read through `π^{p−1} = −p`). On the rank-one object of jump `j`
    with `φ^j = u`, `Hom` is `{c π^j : c^p = (−1)^j u c}`, a line over `𝔽_p`. Inertia `π ↦ ζπ` acts by `ζ^j` and Frobenius
    by `(−1)^j u`. So the rule "jump `j` ↔ `ω^j`" used in the previous bullet is a theorem on the tame period
    `k[π]/(π^{p−1})`; its comparison with `A_cris` and with `O_{K̄}/p` is cited.
  - The local conditions are properties of `ρ`, not of the lattice. An ordinary line, or unipotent inertia with
    `ψ(Frob) ∉ {1, q}`, splits the reduction of every lattice `P⁻¹ρP` with the same diagonal reduction. So the walk's one
    lattice, chosen before any place, satisfies all of them at once, and the class lies in the Selmer group
    `⋂_v res_v⁻¹(L_v)` of `H¹(G_{K,S}, k(ψ))`. At `q` with `ψ|_{G_q} ≠ 1`, "unramified" and "strict" coincide, since
    `#H¹_ur = #H⁰ = 1`.
  - The local groups have order `#k^{[ψ = 1] + [ψ = ω] + [p = ℓ][K_v : ℚ_p]}` (Tate's local Euler characteristic and
    duality, TauCeti's). For `ψ = ω^{a+1}` at `v ∤ ℓ` the brackets are `q^{a+1} ≡ 1` and `q^a ≡ 1`, since the kernel of
    `ω^j` is closed and contains `⟨Frob⟩ ⊔ I`. For the examples `H¹(ℚ_q, ω³) = 0` (the condition at `q` is empty) and
    `H¹(ℚ_q, ω⁻³)` is a line of ramified classes, because `q⁴ ≡ 1 (mod ℓ)`. The exponent `4 = k` that makes `q^k ≡ 1`
    (Billerey–Menares' level condition) is also the exponent that makes the dual `ω⁴` trivial at `q`, so `H²(ℚ_q, ω⁻³) ≠ 0`.
    The congruence condition and the local Euler characteristic count the same thing. Relaxing one place multiplies a Selmer
    group by at most the local order (S74 §3f).
  - A class locally trivial at every place of `S` cuts out, on `Gal(ℚˢ/ℚ(μ_ℓ))`, an abelian extension of `ℚ(μ_ℓ)`
    unramified everywhere, on which `Gal(ℚ(μ_ℓ)/ℚ)` acts through `ψ`. The Artin map is Galois-equivariant, so the class
    becomes a `ψ`-eigenvector of `Cl(ℚ(μ_ℓ)) ⊗ 𝔽_ℓ`, which Stickelberger kills when its scalar `∑ ⌊2c(σ)/ℓ⌋ψ(σ)⁻¹` is
    nonzero. So the strict Selmer group is zero, and relaxing one place gives `#Sel ≤ #H¹(ℚ_{v₀}) = ℓ`. For both examples
    and both twists the Selmer group of the Ribet class is a line (S74 §3g). The order of the full `H¹(G_{ℚ,S})` is not
    needed for this.
  - Trace and determinant alone fix the twist: `(ā − 1)(d̄ − 1) = 0` pointwise, and a group is not a union of two proper
    subgroups. So `ψ = ā/d̄` is `χ` or `χ⁻¹`, with no reducibility argument. For `ψ = ω³` the local `H¹` at `q` vanishes,
    so relaxing everywhere loses nothing, and the same bound gives the whole `H¹(G_{ℚ,S}, k(ω³))`: a line, the value from
    Tate's global Euler characteristic, here without it. For `ω⁻³` one more relaxed place gives `≤ ℓ²`, the upper half
    of the expected plane (S74 §3h).
  - The lower half comes from units. An `S`-unit `W` of `ℚ(μ_ℓ)` in the `ω^a` eigenspace modulo `ℓ`-th powers gives a
    Kummer homomorphism `n ↦ dlog_ζ(n W^{1/ℓ} / W^{1/ℓ})` on `ker ω` that transforms by `ω^{ℓ−a}`. An equivariant,
    `ℓ`-torsion homomorphism on a normal subgroup with cyclic quotient extends to a cocycle along the powers of one
    element, `g₀^ℓ` with `ω(g₀)` a generator; no splitting of `1 → ker ω → G → (ℤ/ℓ)ˣ → 1` is needed. The `ω⁴`
    projections of `1 + ζ` and of a unit above `q` are independent modulo `ℓ`-th powers, as two test primes show by
    reduction. So `H¹(G_{ℚ,S}, k(ω⁻³))` is a plane for both examples: one dimension from the cyclotomic units, one from
    the prime `q` (S74 §3i). The `ω³` side is a line and the `ω⁻³` side a plane, and the difference is the one prime `q`
    with `q⁴ ≡ 1`.
  - Inside the plane the strict condition at `ℓ` picks one line, and it can be named: `[x c₁ + c₂]` with `W₂ W₁ˣ`
    congruent to an `ℓ`-th power modulo `ℓ λ²`, `x = 3` for 13 and `x = 31` for 61. Its local triviality is a statement
    about norms: an automorphism that fixes `ζ` and keeps distances cannot move an `ℓ`-th root of a unit that lies within
    `‖1 − ζ‖ˡ` of `1`. So the plane is the strict line plus the direction of the cyclotomic unit `1 + ζ`, which is what
    relaxing the condition at `ℓ` adds (S74 §3j).
  - The two constructions meet on that line. Ribet's lattice walk gives a class from the modular form (`ρ` reduced
    modulo `ϖ`); Kummer theory gives one from units of `ℚ(μ_ℓ)`. Both lie in the strict line of order `ℓ`, so the walk's
    class is `n • [x c₁ + c₂]` with `0 < n < ℓ`: the extension class of the Eisenstein congruence is, up to a unit of
    `𝔽_ℓ`, the Kummer class of the `ω⁴` part of `π (1 + ζ)ˣ` (S74 §3j (L7), in Lean given §3h's inputs on `ρ`).
- **The bridge to `ρ_f` (6 Dec 2026).** §3h's inputs on `ρ` now come from named classical inputs on Deligne's `ρ_f`
  (`NewformRep`, S74 §3k). Under the congruence `ā_q = 1 + q^{w−1}`, Eichler–Shimura modulo `ϖ` at finite level is
  equivalent to `ρ̄^{ss} ≅ 1 ⊕ ω^{w−1}` on all of `G_ℚ` (Chebotarev in both directions, `residualFrob_iff`). Brauer–Nesbitt
  gives a stable line, the walk gives a lattice with diagonal `(1, ω^{w−1})` in either order, and its swapped half fixes
  the order (`exists_lattice`). Every hypothesis (open congruence subgroups, unramified, span, ordinary line) moves along
  a change of lattice. Both orders come from `ρ_f`: the class of `(1 *; 0 ω³)` spans the strict Selmer line of `ω⁻³`,
  and the class of `(ω³ *; 0 1)` spans all of `H¹(ω³)`.
- **The ζ(−3) loop (6 Dec 2026).** The `ω⁻³` Selmer orders are `ℓ^{v_ℓ(ζ(−3))} = 1` (zero on `S`) and
  `ℓ^{v_ℓ((q⁴ − 1)ζ(−3))} = ℓ` (free at `q`). The `ρ_f` class is ramified at `q` from `NewformRep` alone (S74 §3l;
  the framing with S75's Tate classes is 1.75).
- **Classical link.** The passage from a non-split extension to `H¹` and the unramified condition away from `ℓN` are
  Ribet (1976) and standard since `[memory]`; see Bellaïche–Chenevier (2009) for higher rank. A link that reached a
  classical result: the Frobenius criterion plus FL and Herbrand gives the necessity half of Billerey–Menares' Theorem 1
  (their proof uses a constant term instead; whether this route is in the literature is not known to us). Our link: the walk's lattice
  (1.44) gives the class with an explicit depth `n = v(det P)`. So the field cut out by the class sits inside the field of
  `ρ mod ϖ^{n+1}`, a finite level read off from the walk rather than from compactness. The rank-one value of the
  Fontaine–Laffaille functor is theirs (1982); `ω` through `(−p)^{1/(p−1)}` is Serre's fundamental character of level 1
  (1972). Our link reaches it on TauCeti's category through the tame period alone, with no `A_cris`. The Eisenstein
  lattice of `ρ_f` with the non-split extension in a prescribed order is Ribet's (1976) choice of lattice; our link
  reaches it from the walk's two orders (1.44) and Chebotarev with TauCeti's Brauer–Nesbitt. Selmer structures
  are Bloch–Kato's and Mazur–Rubin's; `#H¹_ur = #H⁰` is classical (Serre, *Galois cohomology* II.5.5 `[memory]`) and is
  TauCeti's theorem here. The step from a vanishing eigenspace to a vanishing Selmer group is Herbrand's half of Herbrand–Ribet read
  cohomologically (Washington §6.3 `[memory]`); the Selmer lines are the Greenberg–Wiles prediction. Our link reaches the
  exact order with one relaxed place and no Poitou–Tate. It also reaches the global value `dim H¹(G_{ℚ,S}, k(ω³)) = 1`
  (Tate's global Euler characteristic with `H² = 0`) this way. The plane is Kummer theory over `ℚ(μ_ℓ)` with the
  `ω`-eigenspace decomposition of the `S`-units mod `ℓ`-th powers (Washington §6, §10 `[memory]`); Tate's global Euler
  characteristic predicts `dim H¹(G_{ℚ,S}, k(ω⁻³)) = 1 + dim H²`, and our link reaches the value `2` from explicit units and
  the local count, with no Poitou–Tate. The strict line is Kummer's and Hilbert's condition for a unit of `ℚ(μ_ℓ)` to be
  a local `ℓ`-th power at `λ`: congruent to an `ℓ`-th power modulo `λ^{ℓ+1}` (Hilbert's *Zahlbericht*, on primary and
  hyperprimary numbers `[memory]`), with `x` read off Kummer's logarithmic derivatives (`φ₄(1 + T) = (2⁴ − 1)B₄/4`). Our
  link reaches the sufficiency half of that criterion by a norm argument on TauCeti's spectral norm, with no Hensel
  lemma.
- **Could parallel.**
  - The same reading for the `GSp₄` walks (1.45–1.48): the off-diagonal block of a non-split Klingen or Siegel lattice
    should be a cocycle with values in `Hom` between the Levi blocks. That is the shape of the genus-two Selmer classes of
    Urban and Skinner–Urban. Not checked in Lean.
  - The depth bound `n ≤ v(b)` (1.44) bounds the level `ϖ^{n+1}` of the class's field by the congruence modulus, an
    effective version of the usual statement.

### 1.51 The two clocks are dual to one coalgebra; the Bell map is dual to `k ↦ p^k` (5 Dec 2026)

- **Status.** Lean, standard axioms. `S73/DirichletCoalgebra.lean` (S73-PLAN §8.6):
  `instHasMulAntidiagonalPNat`, `sum_mulAntidiagonal_pnat`, `DecompCoalg`, `instCoalgebra`,
  `convEquiv`, `arithmeticEquiv`, `dirichletEquiv`, `powerSeriesEquiv`, `cauchyEquiv`,
  `mapCoalgHom`, `powHom_factorClosed`, `bellCoalgHom`, `bell_eq_cauchyEquiv_convPrecomp`.
- **Statement.**
  - For a monoid `M` with finitely many factorisations of each element,
    `Δe_m = ∑_{ab = m} e_a ⊗ e_b`, `εe_m = [m = 1]` is a coalgebra over any commutative semiring. Its convolution algebra is the
    total algebra of `M`.
  - `M = (ℕ, +)` gives the Cauchy coalgebra, with convolution algebra the power series `A⟦X⟧`.
  - `M = (ℕ⁺, ×)` gives the divisor coalgebra, with convolution algebra the arithmetic functions
    under Dirichlet convolution.
  - An injective monoid map whose image is closed under taking factors is a coalgebra map.
    `k ↦ p^k` is one, by unique factorisation, and its dual is the Bell map. So the Bell map is a
    ring map because the powers of `p` are closed under taking factors.
- **Classical link.** Coalgebras of monoids with finite decomposition go back to Cartier; the
  divisor ("Dirichlet") coalgebra is an example in Joni–Rota (1979) `[memory]`. The Bell series is
  Bell's (1915). Mathlib supplied the convolution algebra (`LinearMap.convMul`), the total monoid
  algebra and `CoalgHom.convPrecomp`. Our links reaching the classical results:
  - the corpus's Cauchy and Dirichlet algebras (the "two clocks", SIDE-NOTE-2026-12-03 §3) are one
    construction for two monoids;
  - the Bell map is the restriction along a coalgebra map, and that is why it is multiplicative;
  - `ℕ⁺` received the `HasMulAntidiagonal` instance listed as a TODO in Mathlib.
- **Could parallel.**
  - Any factor-closed submonoid gives a ring map on Dirichlet series by restriction. The
    integers prime to `N` give the removal of the Euler factors at `p ∣ N`; the `N`-smooth
    integers give the finite Euler product.
  - The divisor coproduct with the divided-power product `∏_p (a_p+b_p choose a_p)` is a Hopf
    algebra with antipode `e_n ↦ λ(n)e_n` (Liouville). By hand only.
  - Characters of the Hopf algebra of symmetric functions are the local factors (Witt vectors,
    `CauchyDirichlet/Witt.lean`); its antipode is the Dirichlet inverse. Proposed in S73-PLAN §8.6.

### 1.52 Euler factors are characters of `Λ`; the antipode is the inverse Euler factor (5 Dec 2026)

- **Status.** Lean, standard axioms. `S73/EulerHopf.lean` (S73-PLAN §8.7): `hCoalgHom`,
  `hSeries`, `coeff_hSeries`, `conv_antipode_mul`, `hSeries_antipode_mul`,
  `coeff_hSeries_antipode`, `heckeChar`, `hSeries_antipode_heckeChar`,
  `hSeries_heckeChar_mul_heckePoly`, `apply_prime_pow_eq_heckeChar`, witness
  `heckeChar_one_zero_hs`. Built on TauCeti's Hopf algebra of symmetric functions and on
  `S73/DirichletCoalgebra.lean` (1.51).
- **Statement.**
  - `e_k ↦ h_k` is a coalgebra map from the Cauchy coalgebra to `Λ`, so `f ↦ ∑ f(h_n)Xⁿ` is a ring
    map from the convolution algebra of `Λ` to power series.
  - For a character `χ`, `χ ∘ S` is the convolution inverse, with series `∑ (−1)ⁿχ(e_n)Xⁿ`.
  - The character `e₁ ↦ a`, `e₂ ↦ c`, `e_{≥3} ↦ 0` has series `1/(1 − aX + cX²)`. So a function
    whose Bell series at `p` is that Euler factor has `f(p^k) = h_k(α, β)`, with `α + β = a`,
    `αβ = c`.
- **Classical link.** Symmetric functions as a Hopf algebra and `H(X)E(−X) = 1` (Geissinger 1977;
  Macdonald I.5) `[memory]`. The Euler factor of an eigenform as `h_k` of its Satake parameters is
  the Satake isomorphism for `GL₂` (Satake 1963). TauCeti supplied the Hopf algebra and its
  antipode. Our links reaching these:
  - the same coalgebra map mechanism as the Bell map (1.51), with target `Λ` instead of the
    divisor coalgebra;
  - Bell.lean's fermionic inverse is the antipode of `Λ`, and the multiplicative sieve gives the
    Satake character.
- **Could parallel.**
  - `H²(E × E) = λ²(V + V) = λ²V + V·V + λ²V` for `V = [α] + [β]`. On the cross term of
    `NS(E_i × E_i)`, the swap of the factors is the Rosati involution, which is complex conjugation
    for a CM curve and so agrees with `Gal(ℚ(i)/ℚ)`. Then `Δ` gives `ζ(s − 1)` and `Γ_i` gives
    `L(χ₋₄, s − 1)`: the Dirichlet `L`-function is the braiding-odd chord (S73-PLAN §8.7).
  - `H^k(E^n) = λ^k(nV)`, with `B_n → S_n` permuting the strands. The Hodge ring of `E^n` is
    generated by divisors (Murasaki, Imai) `[memory]`, so every Hodge class is a product of the
    four curves placed between pairs of strands.

### 1.53 `Ext¹` by the cobar complex: the power sums, the Adams operations, group `H¹` (5 Dec 2026)

- **Status.** Lean, standard axioms (S73-PLAN §8.8, S74 handover).
  - `S73/CobarExt.lean`: `cobarD0`, `cobarD1`, `cobarD1_comp_cobarD0`, `ker_cobarD1`,
    `sub_mem_skewPrimitive`, `Ext1`, `Ext1.map`, `Ext1.map_comp`, `ext1OneEquiv`.
  - `S73/LambdaExt.lean`: `skewPrimitive_one_eq_span`, `ext1BasisPsum`, `adams`,
    `adamsBialgHom`, `adams_comp`, `ext1_adams_basis`.
  - `S73/GroupExt.lean`: `ev2_comul`, `isGroupLike_charElem`,
    `mem_cocycles₁_iff_mem_skewPrimitive`, `mem_coboundaries₁_iff`, `h1EquivExt1`, `ribet_ext1`.
- **Statement.**
  - For grouplike `g, h`, `Ext¹_C(R_h, R_g)` is the `(g, h)`-skew-primitives modulo `R(g − h)`,
    functorial in coalgebra maps. In a bialgebra, `Ext¹(R, R)` is the primitive elements.
  - The primitives of `Λ_ℚ` are the span of the power sums, so `Ext¹_Λ(ℚ, ℚ)` has basis
    `p₁, p₂, …`.
  - `ψⁿ : p_k ↦ p_{nk}` is a bialgebra map with `ψᵐψⁿ = ψ^{mn}`, acting on `Ext¹` by
    `[p_k] ↦ [p_{nk}]`.
  - For a finite group `G`, the decomposition coalgebra of `G` is `𝒪(G)`. The 1-cocycles of
    `κ(ψ)` are its `(ψ, 1)`-skew-primitives, the coboundaries are `κ(ψ − 1)`, and
    `H¹(G, κ(ψ)) ≅ Ext¹_{𝒪(G)}(κ, κ_ψ)`. S74's Ribet class is a nonzero comodule `Ext¹` class.
- **Classical link.** Cobar complex (Adams 1956), comodule `Ext` by skew-primitives
  (Etingof–Gelaki–Nikshych–Ostrik §1.9), `H¹` as comodule `Ext¹` (Jantzen I.4), primitives of
  `Λ_ℚ` (Geissinger 1977, Zelevinsky 1981), Adams operations (Adams 1962) `[memory]`. Mathlib
  lists the skew-primitive quotient as `Ext¹` in a TODO. Our links reaching these:
  - the Dirichlet coalgebra of 1.51 for a finite group is `𝒪(G)`;
  - the doubling map `μΔ` proves the power-sum statement.
- **Could parallel.**
  - The power sums are the von Mangoldt coordinates: on an Euler factor, `p_n ↦ αⁿ + βⁿ`, and
    `Λ_f(pⁿ) = (αⁿ + βⁿ) log p` (DICTIONARY §14). `ψⁿ` is the Euler factor over residue degree
    `n` (Frobenius on Witt vectors).
  - Hopf invariant one: `ψ²ψ³ = ψ³ψ²` on `K̃(S^{2n} ∪ e^{4n})` (Adams–Atiyah), and Adams' `h_i`
    as primitives of the dual Steenrod algebra (proposals A and C of S73-PLAN §8.8).
  - Mixed Tate motives as comodules (Deligne–Goncharov, Brown): `Ext¹` of a motivic Hopf
    algebra. Conjectural for `V_f` of weight 4.

### 1.54 The attaching map as a ψ-extension: the e-invariant, and Hopf invariant one is sharp (5 Dec 2026)

- **Status.** Lean, standard axioms. `S73/HopfEInvariant.lean` (S73-PLAN §8.9): `IsPsiCocycle`,
  `cocycle_eq_eInv`, `isCoboundary_iff`, `eInv_add_cob`, `not_isCoboundary_of_odd`, `m_dvd`,
  `exists_odd_cocycle_iff`, `exists_cocycle_eInv_iff`, `not_exists_cocycle_three`, `gen_one`,
  `TwoCell.psi_comp`, `TwoCell.psi_mul`, `TwoCell.isPsiCocycle_of_comp`,
  `adamsAtiyah_hypotheses_iff`. Uses TauCeti's Adams–Atiyah test and its arithmetic.
- **Statement.**
  - The Adams operations on `K̃(S^{2r} ∪_f e^{4r})` are given by a cocycle
    `b(kl) = lʳb(k) + k²ʳb(l)`, and every such cocycle (`r ≥ 1`) is `e(k²ʳ − kʳ)` for one
    rational `e`. It is split iff `e ∈ ℤ`.
  - An odd `b(2)` (odd Hopf invariant) occurs iff `r ∈ {1, 2, 4}`. In those weights the
    extension group is `ℤ/m(r)`, `m(r) = 2ʳ(2ʳ − 1) = 2, 12, 240`.
  - The hypotheses of the Adams–Atiyah test hold on a two-cell ψ-ring with odd `h` exactly when
    `r ∈ {1, 2, 4}`. The `r = 1` witness is `K̃(ℂP²)`, `b_k = C(k, 2)`.
- **Classical link.** Hopf invariant one: Adams 1960, Adams–Atiyah 1966; the e-invariant: Adams,
  *J(X) IV*, 1966 `[memory]`. TauCeti has the test. Our links reaching these:
  - the cocycle is the `(χ_{2r}, χ_r)`-skew-primitive law of 1.53, with the coboundary
    `χ_{2r} − χ_r = g − h` of the cobar complex;
  - the classification adds the converse (witnesses) to TauCeti's direction.
- **Could parallel.**
  - Dirichlet series: `b = e(χ_{2r} − χ_r)` gives `e(ζ(s − 2r) − ζ(s − r))`. In weight 0 the
    cocycles are the additive functions behind the derivations `D_ℓ` (DICTIONARY §14).
  - `m(4) = 240 = |π₇ˢ|`, the constant of `E₄` and `−8/B₄`; `m(2) = 12 = |π₃ˢ|/2`, the factor
    2 being the real refinement (Adams) `[memory]`. These are parallels; the unstable ψ-module
    group is the theorem.
  - Ribet's lattice (S74) and the two-cell complex are both non-split extensions forced by a
    congruence: `a_ℓ ≡ 1 + ℓ³` there, `b(2) ≡ h (mod 2)` here.

### 1.55 `K(ℂP²)` as a λ-quotient of `ℤ[L]`; line-generated pre-λ rings have `ψᵏψˡ = ψᵏˡ` (5 Dec 2026)

- **Status.** Lean, standard axioms. `S73/ComplexProjectiveK.lean` (S73-PLAN §8.10):
  - `IsLineGenerating.adams_adams`, `IsLineGenerating.adams_mul`;
  - `isLambdaIdeal_cube`, `key_identity`;
  - `adams_x`, `adams_x_sq`, `lambda_two_x`, `adams_two_x`;
  - `basisK`, `e_injective`, `e_mul`, `mem_range_e_iff`, `adams_e`;
  - `isPsiCocycle_gen_one_of_lambda`.

  Uses TauCeti's pre-λ structures, line-monomial structure, λ-ideals, quotients and Adams
  operations.
- **Statement.**
  - In a pre-λ ring additively generated by product-closed line elements, every `ψᵏ` is a ring
    map and `ψᵏψˡ = ψᵏˡ`.
  - `(L − 1)³` generates a λ-ideal of `ℤ[L]`. On `K = ℤ[L]/((L − 1)³)`, free on `1, x, x²` with
    `x = L − 1`, we have `ψᵏ x = k x + C(k, 2) x²` and `λ² x = −x`.
  - The augmentation ideal, with TauCeti's `ψᵏ`, is the two-cell ψ-ring `TwoCell 1` with
    `b_k = C(k, 2)`.
- **Classical link.** Atiyah, *K-theory* (1967): `K(ℂPⁿ) = ℤ[L]/((L − 1)^{n+1})` `[memory]`.
  Adams operations on line bundles, `ψᵏL = Lᵏ` (Adams 1962). Our links reaching these:
  - TauCeti's line-monomial λ-ring, quotiented by a λ-ideal (identity `key_identity`), is
    `K(ℂP²)`;
  - restricted to the augmentation ideal, it is §8.9's `r = 1` witness.
- **Could parallel.**
  - Over `ℚ`, `c = log L = x − x²/2` diagonalises the operations: `ψᵏc = kc`, `ψᵏc² = k²c²`.
    That is the rational coboundary of 1.54 with `e = 1/2 = C(k, 2)/(k² − k)`. So the e-invariant
    of `ℂP²` is minus the `x²`-coefficient of `log(1 + x)`: the Chern character's correction
    (Adams defines the e-invariant through `ch`, *J(X) IV*) `[memory]`.
  - The λ-ideal proof is the vanishing of a third finite difference of `m ↦ log(1 + uᵐs)`. For
    `ℂPⁿ` the order would be `n + 1` (S73-PLAN §8.10, proposal A‴).

### 1.56 `K(ℂPⁿ)` for every `n`; `K(ℍP²)` in `K(ℂP⁵)`, `ψᵏy = k²y + gen 2 k · y²` (5 Dec 2026)

- **Status.** Lean, standard axioms. `S73/ProjectiveK.lean` (S73-PLAN §8.11):
  - `IsLineGenerating.totalSeries_mul`, `IsLineGenerating.isLine_inv`,
    `IsLineGenerating.quotient`;
  - `isLambdaIdeal_span_mul`, `isLambdaIdeal_span_pow`, `isLambdaIdeal_P`;
  - `adams_x`, `adams_x_pow_triangular`, `lambda_succ_x`, `equivAdj`, `basisP_apply`;
  - `isLine_uInv`, `y_cube`, `adams_y`, `adams_y_sq`, `lambda_succ_y`, `adams_two_y`;
  - `eH_injective`, `eH_mul`, `adams_eH`, `isPsiCocycle_gen_two_of_lambda`.

  Uses TauCeti's pre-λ structures, line-monomial structure, λ-ideals, quotients and Adams
  operations, and Mathlib's `AdjoinRoot.powerBasis'`.
- **Statement.**
  - In a line-generated pre-λ ring, `λ_t(ℓz) = λ_{ℓt}(z)` for a generating line `ℓ`. If `I` is a
    λ-ideal, so is `(ℓ − 1)I`; hence `(ℓ − 1)ᴺ` generates a λ-ideal for every `N`.
  - `K(ℂPⁿ) = ℤ[L]/((L − 1)^{n+1}) ≅ ℤ[x]/(x^{n+1})`, with `ψᵏx = (1 + x)ᵏ − 1`, `ψᵏ` triangular
    with diagonal `kʲ`, and `λ^{i+1}x = (−1)ⁱx`.
  - In `K(ℂP⁵)`, `L⁻¹` is a line and `y = L + L⁻¹ − 2` has `y³ = 0`,
    `ψᵏy = k²y + (k²(k² − 1)/12)y²` and `λ^{i+1}y = (−1)ⁱ(i + 1)y`. The span of `y, y²` with
    TauCeti's `ψᵏ` is the two-cell ψ-ring `TwoCell 1` of weight 2 with `b_k = gen 2 k`.
- **Classical link.** Atiyah, *K-theory* (1967), `K(ℂPⁿ)`; Adams (1962) and Adams–Atiyah (1966),
  Adams operations and Hopf invariant one; the pullback of the quaternionic line along
  `ℂP⁵ → ℍP²` is `L ⊕ L̄` `[memory]`. Our links reaching these:
  - the twisting lemma, from line generation alone, gives the λ-ideals `((L − 1)^{n+1})`, so
    TauCeti's line-monomial λ-ring has `K(ℂPⁿ)` as a quotient for every `n`;
  - the Chebyshev recursion for `Lᵏ + L⁻ᵏ` gives §8.9's `r = 2` witness `k²(k² − 1)/12` from
    TauCeti's Adams operations.
- **Could parallel.**
  - The e-invariants are Chern-character corrections: `x = e^c − 1 = c + c²/2 + …` gives `1/2`,
    and `y = 2cosh c − 2 = c² + c⁴/12 + …` gives `1/12` (exact series by sympy).
  - For `r = 4`, `c⁴ = x⁴ − 2x⁵ + (17/6)x⁶ − …` in `K(ℂPⁿ) ⊗ ℚ` and `c⁴ = y² − y³/6 + …` in
    `ℤ[y] ⊗ ℚ`: a factor `6` that line bundles do not remove. Expected, not proved: `𝕆P²` needs
    a λ-ring beyond line bundles.
  - `λ_t(x) = (1 + Lt)/(1 + t)` and `λ_t(y) = 1 + yt/(1 + t)²`: the complex and quaternionic
    classes have total operations with poles of order one and two at `t = −1`.

### 1.57 `K(ℍPⁿ)` = conjugation invariants of `K(ℂP^{2n+1})`, for every `n` (5 Dec 2026)

- **Status.** Lean, standard axioms. `S73/QuaternionicK.lean` (S73-PLAN §8.12):
  - `u_mul_v`, `isLine_v`, `x_pow_mul_v_pow`, `eq_zero_of_zsmul_x_pow`;
  - `y_eq_mul`, `y_pow_succ`, `totalSeries_y`, `lambda_succ_y`, `adams_two_y`;
  - `pow_add_pow_eq_cheb`, `cheb_eq_chebyshevC`, `coeff_cheb`, `coeff_cheb_self`, `adams_y`,
    `adams_y_pow_triangular`;
  - `linearIndependent_y`, `ofAdjH_injective`, `equivH`;
  - `conj_conj`, `conjHom`, `isLambdaSubring_fixedConj`, `fixedConj_eq_range`,
    `isLambdaSubring_range`, `lambda_y_pow_mem`, `lamH`.

  Uses TauCeti's λ-subrings, `PreLambdaHom.ofClosure` and Adams operations, and Mathlib's
  `Chebyshev.C`.
- **Statement.**
  - In `K(ℂP^{2n+1}) = ℤ[x]/(x^{2n+2})`, `L ↦ L⁻¹` is an involutive λ-endomorphism. Its fixed
    λ-subring is exactly `ℤ[y] ≅ ℤ[Y]/(Y^{n+1})`, with `y = L + L⁻¹ − 2`.
  - `λ_t(y) = 1 + yt/(1 + t)²`.
  - `ψᵏy = C_k(y + 2) − 2 = ∑_j (C(k + j + 1, 2j + 2) + C(k + j, 2j + 2)) y^{j+1}`, triangular on
    `yʲ` with diagonal `k^{2j}`.
- **Classical link.** Our links reaching classical results:
  - Adams (1962) and Atiyah (1967): `K(ℍPⁿ) = ℤ[y]/(y^{n+1})` and `ψᵏ` on it `[memory]`.
  - `R(SU(2)) = R(T)^W`, and Atiyah–Segal (1969) `K(BSU(2)) = K(ℍP^∞)` `[memory]`.
  - Lucas/Chebyshev `C_k(L + L⁻¹) = Lᵏ + L⁻ᵏ` (Mathlib `Chebyshev.C`).
  - Our route: twisting (1.56) makes `L⁻¹` a line. Conjugation is then a λ-map by
    `ofClosure`, and a socle and `x`-adic-order argument identifies its invariants.
  - Parallel formalisation: DeepMind PaperLib has the untruncated `R(T)^W` on its own
    `PreLambdaRing` class (`laurentInvFixed`, `chebyshevFixedEquiv`, `chebyshev_adamsOp_X` with
    Dickson polynomials; read 5 Dec 2026, S73-PLAN §8.12 scan).
- **Could parallel.**
  - *Parity:* conjugation is `(−1)ᵃ` on `xᵃ/x^{a+1}`, and `K(ℍPⁿ)` is the even part (S49
    `(−1)^F`).
  - *Hecke:* `L = e^{iθ_p}`, `y + 2 = a_p/p^{(k−1)/2}`, `ψʲ` = power sums = coefficients of
    `−L′/L`, and SU(2) = Sato–Tate. The Eichler–Selberg weight `P_k(t, p) = h_{k−2}(α, β)` in
    `Hub/TauTermByTerm` is a symmetric power of the same class.
  - *Descent:* `φ ↔ φ̄` on `H¹(E_i)/ℚ(i)` is the same involution up to the norm twist. Then
    `λ²(2φ + 2φ̄) = φ² + φ̄² + 4φφ̄` is `LH2Gauss`'s `ζ_{ℚ(i)}(s − 1)⁴ L(ψ) L(ψ̄)`, with the `4`
    being rank NS (proposal P2–P3, S73-PLAN §8.12).
  - *ζ-values:* §8.9's `ℤ/12`, `ℤ/240` with `12 = −1/ζ(−1)`, `240 = 2/ζ(−3)`, and `Θ_{E₈} = E₄`.

### 1.58 λ-rings map to big Witt vectors; ghost = Adams = log-derivative of the Euler factor (5 Dec 2026)

- **Status.** Lean, standard axioms. `S73/LambdaWitt.lean` (S73-PLAN §8.13):
  - `wittCoord_succ`, `wittSeries_ofSeries`, `ofSeries_wittSeries`, `oneSeriesEquiv`;
  - `toWitt`, `wittSeries_toWitt`, `toWitt_of_isLine`, `toWitt_add_of_isLine`,
    `ghostSeries_toWitt`, `ghostMap_toWitt`, `map_toWitt`, `toWitt_lineMonomial_of`;
  - `bell_logDeriv_eq`, `bell_logDeriv_lambda`, `logDeriv_apply_prime_pow`,
    `bell_logDeriv_witt`, `logDeriv_heckePoly`, `logDeriv_zeta`.

  Uses the corpus's `wittSeries` and `bell`, and TauCeti's `PreLambdaStructure`, `adamsSeries`.
- **Statement.**
  - `W(R) ≅ (1 + XR⟦X⟧, ×)` by `x ↦ ∏(1 − x_nXⁿ)`.
  - Every pre-λ structure gives an additive `σ : R → W(R)` with `E(σz) = λ_{−X}(z)`. Lines go to
    Teichmüller vectors, and the ghost components are the Adams operations, `w_n(σz) = ψⁿz`.
  - If the Euler factor of `f` at `p` is `1/ε(λ_{−X}z)`, then
    `(f⁻¹ ⋆ D_{v_p} f)(pⁿ) = ε(ψⁿz)`: Hecke `αⁿ + βⁿ`, and `ζ` gives `Λ(pⁿ)/log p = 1`.
- **Classical link.** Our links reaching classical results:
  - Grothendieck (1958), Atiyah–Tall (1969): `λ`-rings map to `W`, ghost `= ψ` `[memory]`.
  - Witt (1937), Cartier: `W(A) ≅ 1 + tA⟦t⟧` (already in the corpus's `Witt.lean` header).
  - von Mangoldt `Λ = μ ⋆ log`, and `L′/L` as traces of Frobenius powers.
  - Parallel formalisation: PaperLib's `oppositeSeries`, `ghostComponent_oppositeSeries`, on its
    own `PreLambdaRing` class.
  - Our route: an explicit recursion for the coordinates, then the ghost identity by cancelling
    the unit `λ_{−X}` between the corpus's `θE = −gE` and TauCeti's generating identity.
- **Could parallel.**
  - *ETA-MONOID:* `r ↦ η^r` sends sums to products, like `λ_t`; the η-quotient monoid may map to
    `W` the same way.
  - *Bell hub* (REVIEW 30 Nov, S66): the hub's local factors are now `σ` of λ-ring elements, and
    the Witt product (`wittSeries_rankinSelberg`) is the λ-ring product when that is special.
  - *DICTIONARY §14:* `D_log` is the ghost map.

### 1.59 `H² = λ²(H¹ ⊕ H¹)`, Hodge numbers of `Eⁿ`, and descent by root-squaring (5 Dec 2026)

- **Status.** Lean, standard axioms. `S73/LambdaH2.lean` (S73-PLAN §8.13):
  - `lambda_hodge`, `lambda_two_E`, `lambda_two_H1`, `H2_eq`;
  - `eulerFactor_add`, `eulerFactor_of`, `eulerFactor_H2`, `eulerFactor_H2_eq_h2CharPoly`,
    `adams_two_H2`, `ev_adams_H2`;
  - `exists_add_mul_eq`, `bell_h2Fun_mul_eulerFactor`;
  - `eq_of_eq_on_of`, `teichmuller_add_teichmuller_neg`, `graeffe`, `eulerFactor_twist`,
    `bell_h2_split`, `bell_h2_inert`;
  - `H2_comm`, `lineMonomialMapDomain_H2`, `conj_H2`.
- **Statement.**
  - In TauCeti's line-monomial `ℤ[M]`: `λᵏ(n([a] + [b])) = Σ_{i+j=k} C(n,i)C(n,j)[aⁱbʲ]`, so
    `λ²(2([a] + [b])) = [a²] + [b²] + 4[ab]`.
  - Its Euler factor is S62's `h2CharPoly(α + β, αβ)`, the inverse Bell series of `h2Fun` at every
    odd `p` when `α + β = a_p(E)` and `αβ = p`.
  - `E(z)·E([−1]z) = V₂E(ψ²z)` for every `z ∈ ℤ[S]`, and `E([−1]z)(X) = E(z)(−X)`. So at an inert
    prime `Bell_p(h2Fun)·Bell_p(h2TwFun) = 1/V₂E(H²(α², β²))`, and at a split prime it is the
    product of the factors at `𝔭` and `𝔭̄`, whose parameters are swapped.
- **Classical link.** Our links reaching classical results:
  - Hodge numbers `h^{i,j}(Eⁿ) = C(n,i)C(n,j)` (exterior algebra on `H¹`) `[memory]`.
  - Künneth for `H²(E × E)` (S62, by hand) is now a λ-ring identity.
  - Graeffe's root-squaring `det(1 − FX)det(1 + FX) = det(1 − F²X²)` (Dandelin 1826,
    Lobachevsky 1834, Graeffe 1837) `[memory]`, here as the local Artin formalism
    `L_p(ρ)L_p(ρ ⊗ χ₋₄) = L_{(p)}(ρ|_{G_{ℚ(i)}})` (Artin 1923, 1930) `[memory]`.
  - The global identity is S62's `LH2Gauss_mul_eq`.
  - Our route: the extension principle `eq_of_eq_on_of` reduces every such identity to one
    eigenvalue, through `W`.
- **Could parallel.**
  - *Four curves* (key fact): the `4` is `C(2,1)²`, and in `Eⁿ` the Tate lines over `ℚ(i)` in
    degree `2i` number `C(n,i)²`.
  - *Parity* (S49): the twist by `[−1]` is `X ↦ −X`, a grading sign.
  - *Genus two is orthogonal* (key fact): `λ²` of the four lines of an abelian surface splits
    off the polarisation line and leaves the `5` of `Spin(3, 2)`.
  - *§8.12:* complex conjugation on eigenvalues and `L ↦ L⁻¹` on `K(ℂP^{2n+1})` are the same
    λ-involution, in arithmetic and unitary normalisation.

### 1.60 Genus two through `λ²`: `Λ²(4) = 1 ⊕ 5`, `B₂ = C₂`, and Euler factors of lifts (5 Dec 2026)

- **Status.** Lean, standard axioms. `S73/GenusTwoLambda.lean` (S73-PLAN §8.14):
  - `lambda_two_add`, `lambda_succ_add_of_isLine` (any pre-λ-ring);
  - `lambda_two_spinor`, `lambda_three_spinor`, `lambda_four_spinor`, `lambda_spinor_of_five_le`;
  - `lambda_two_standard`, `standard_eq_spinor`, `lambda_four_standard`, `lambda_five_standard`,
    `lambda_standard_of_six_le`;
  - `eulerFactor_spinor_eq`, `eulerFactor_standard_eq`, `eulerFactor_lambda_two_spinor_eq`;
  - `sigma`, `wittSeries_sigma`, `sigma_eq_map_toWitt`, `map_toWitt_mul`, `eulerFactor_mul`,
    `eulerFactor_pair_mul`, `eulerFactor_pair_mul_eq`;
  - `eulerFactor_of_mul`, `eulerFactor_standard_sk`, `eulerFactor_standard_eq_mul`,
    `H2_eq_genus_two`;
  - `wedge2_diagonal`, `sum_of_wedge2_diagonal`, `trace_wedge2_diagonal`,
    `transpose_mul_J4_mul_diagonal`, `wedge2_diagonal_mulVec_omega`.
- **Statement.**
  - For `V = ([a] + [a′]) + ([b] + [b′])` in `ℤ[S]` with `aa′ = bb′ = q`: `λ²V = [q] + W`,
    `W = [q] + V₁V₂`; `λ³V = [q]V`, `λ⁴V = [q²]`; `λ²W = [q](V² − λ²V)`, `λ⁴W = [q³]W`,
    `λ⁵W = [q⁵]`.
  - `E(V) = 1 − a₁X + a₂X² − qa₁X³ + q²X⁴` and
    `E(W) = (1 − qX)(1 − (a₂ − 2q)X + (q(a₁² − 2a₂) + 2q²)X² − q²(a₂ − 2q)X³ + q⁴X⁴)`.
  - `σ : ℤ[S] →+* W(S)`, `[s] ↦ [s]_W`, equals `ε ∘ λ_t`, and `E(zw) = E(σz · σw)`.
  - `E([r]z)(X) = E(z)(rX)`; Saito–Kurokawa `E(W) = (1 − qX)L_p(f, p^{k−1}X)L_p(f, p^{k−2}X)`;
    Yoshida `E(W) = (1 − qX)RS(f × g)`; `E × E′`: `E(H²) = (1 − qX)²RS`.
  - S41: for diagonal `g`, the eigenvalue class of `Λ²g` is `λ²` of that of `g`;
    `diag(d)ᵀJ₄diag(d) = qJ₄` iff `d₀d₂ = d₁d₃ = q`, and then `Λ²g ω = qω`.
- **Classical link.** Our links reaching classical results:
  - `Λ²(4) = 1 ⊕ 5` for `Sp(4)` and the coincidence `B₂ = C₂` (É. Cartan) `[memory]`, here
    `λ²V = [q] + W` and `λ²W = ν·Sym²V`.
  - Andrianov's spinor factor (1974) and the standard factor in its coefficients, the formula
    PaperLib's `ExteriorStdPol4` attributes to Böcherer–Schmidt `[memory]`.
  - The L-functions of Saito–Kurokawa lifts (Andrianov, Maass, Zagier) and Yoshida lifts
    (Yoshida 1980) `[memory]`.
  - Rankin–Selberg as the Witt product (S57) now follows from `σ` being a ring map.
  - Our route: λ-ring identities on eigenvalue classes, Witt vectors for products, and the
    extension principle (1.59) for twists. PaperLib has the matrix version on a field.
- **Could parallel.**
  - *Genus two is orthogonal* (key fact): the 4 is the spinor and the 5 the vector of
    `Spin(3, 2)`; S41's `ω` is the line `[q]` and its `perpBasis` spans `W`.
  - *Four curves* (key fact): P2's `H²(E × E)` is the case `V₁ = V₂`, with
    `W = [ab] + ([a] + [b])²`.
  - *The split* (key fact): the Tate lines `[q]` sit on the diagonal, and the transcendental
    part is the cross term `V₁V₂`, a Rankin–Selberg (`Hom`) factor.
  - *S66*: `χ₁₀` is a Saito–Kurokawa lift; its standard factor would be
    `eulerFactor_standard_sk`.

### 1.61 `Λ²g = [ν] + W` for every symplectic similitude: `GSp(4) → GO(3, 2)` (5 Dec 2026)

- **Status.** Lean, standard axioms. `S73/GenusTwoSplit.lean` (S73-PLAN §8.15):
  - `IsGSp`, `det_eq_sq_of_isGSp`, `mul_J4_mul_transpose_of_isGSp`, `IsGSp.transpose`;
  - `act_omega_of_isGSp`, `wedge2_mulVec_omega_of_isGSp`, `pf_act_of_isGSp`,
    `pfPair_act_of_isGSp`, `pfPair_act_omega_of_isGSp`, `act_mem_perp_of_isGSp`;
  - `adapted`, `adaptedInv`, `wedge2Adapted`, `wedge2Perp`, `wedge2Adapted_last`,
    `charpoly_wedge2_of_isGSp`, `charpoly_wedge2Perp_diagonal`;
  - `isGSp_parabolic` (witness).
- **Statement.** If `gᵀJ₄g = νJ₄` then `det g = ν²`. If moreover `ν` is a non-zero-divisor (`ν = p`
  over `ℤ` is allowed): `gJ₄gᵀ = νJ₄`, `Λ²g ω = νω`, `Pf(Λ²g a, Λ²g b) = ν²Pf(a, b)`,
  `Pf(Λ²g a, ω) = νPf(a, ω)`, and `χ(Λ²g) = (X − ν)χ(Λ²g|_{ω^⊥})`. On the torus
  `χ(Λ²g|_{ω^⊥})` has the roots `q` and `V₁V₂`.
- **Classical link.** Our links reaching classical results:
  - `Λ²(4) = 1 ⊕ 5` and `GSp(4) → GO(5)` (É. Cartan) `[memory]`, for the whole group.
  - `det g = ν²` for symplectic similitudes, by the Pfaffian `[memory]`.
  - Our route: S41's Plücker coordinates, with the adjugate in place of an inverse, and a
    unimodular basis adapted to `ω^⊥`, so the factorisation holds over `ℤ`.
- **Could parallel.**
  - *Genus two is orthogonal* (key fact), now for all of `GSp(4)`, not only its torus (1.60).
  - *The `2`*: over `ℤ` the split is a filtration with quotient `ℤ(ν)`, and `ω ↦ −2`. This is
    the same `2` that `eq_sum_perpBasis` divides by, and the index of `ℤω ⊕ ω^⊥` in `Λ²ℤ⁴`.
  - *Frobenius*: for an abelian surface over `𝔽_p`, `g = Frob` on `H¹` has `ν = p`, and the
    theorem gives `det(1 − Frob X | H²) = (1 − pX)·det(1 − Frob X | W)` integrally.

### 1.62 The parity as the twist by `[−1]`: supertrace, Lefschetz, half-spin modules (6 Dec 2026)

- **Status.** Lean, standard axioms. `S73/ParityLambda.lean` (S73-PLAN §8.16, proposal P4):
  - `totalSeries_sum_lines`, `lambda_sum_lines_eq_zero`, `sum_pow_mul_lambda_sum_lines`;
  - `lambda_of_mul`, `lambda_neg_one_mul`, `ev_lambda_neg_one_mul`;
  - `str_E`, `ev_str_E`, `ev_str_E_twist`;
  - `evenPart`, `oddPart`, `evenPart_spinor`, `oddPart_spinor`, `evenPart_sub_oddPart`,
    `evenPart_add_oddPart`, `ev_evenPart_sub_oddPart`, `evenPart_neg_one_mul`,
    `oddPart_neg_one_mul`;
  - `x_dvd_conj_sub`, `conj_x_pow`, `conj_x_pow_mul`.
- **Statement.**
  - In any pre-λ-ring, for lines `ℓᵢ`: `Σ_k cᵏλᵏ(Σℓᵢ) = ∏(1 + cℓᵢ)`, and `λᵏ = 0` above the rank.
  - In `ℤ[S]`: `λᵏ([−1]z) = [(−1)ᵏ]λᵏz`. The twist by the sign line is `(−1)^F` on `ΛV`.
  - Genus one: `ε(1 − V + λ²V) = 1 − (α + β) + αβ`; for the twist, `1 + (α + β) + αβ`.
  - Genus two (`aa′ = bb′ = q`): `Λ^{even} = (1 + [q] + [q²]) + W`, `Λ^{odd} = (1 + [q])V`,
    `Λ^{even} ∓ Λ^{odd} = ∏(1 ∓ [ℓ])`; the twist fixes `Λ^{even}` and negates `Λ^{odd}`.
  - `K(ℂPᵐ)`: `conj(xᵃc) ≡ (−1)ᵃxᵃc (mod x^{a+1})`.
- **Classical link.** Our links reaching classical results:
  - The supertrace is the Lefschetz number, `#E(𝔽_p) = 1 − a_p + p` and
    `#A(𝔽_q) = det(1 − F | H¹)` (Weil) `[memory]`.
  - The two parity halves of `H*` of an abelian surface are the Lefschetz decomposition
    `(1 + ω + ω²) ⊕ P²` and `H¹ ⊗ (1 + ω)` `[memory]`; as half-spin modules of
    `Spin(H¹ ⊕ H¹^∨)`, Mukai's picture (Mukai; Golyshev–Lunts–Orlov) `[memory]`.
  - Conjugation acts on `H^{2a}(ℂPᵐ)` by `(−1)ᵃ` `[memory]`, here on the `x`-adic graded of `K`.
  - Our route: one sign line in the λ-ring gives all three, through `λ_t(ℓz) = λ_{ℓt}(z)`.
- **Could parallel.**
  - *S49 (parity top level)*: `(−1)^F` on `ΛH¹` is the twist by `[−1]`; its supertrace is the
    point count and its trace the twisted count. The weight-parity sign of 1.12, the parity
    condition of 1.26 and the reflection `ι` of 1.41 are further instances.
  - *Genus two is orthogonal*: the even half-spin module contains the 5 (`W`), the odd one is the
    4 tensored with the Lefschetz 2.
  - *PHYSICS-LINKS A16 (primon gas)*: the fermionic Fock space on `H¹(E)` with Frobenius has
    supertrace `#E(𝔽_p)`; at `E_i`, `p = 5`, it is `8`.

### 1.63 The e-invariant orders as ζ-values: `2, 12, 240` (6 Dec 2026)

- **Status.** Lean, standard axioms. `S73/ZetaBridge.lean` (S73-PLAN §8.17, proposal P5):
  - `m_one`, `m_two`, `m_three`, `m_four`; `zeta_neg_one`, `zeta_neg_seven`;
  - `m_one_mul_zeta`, `m_two_mul_zeta`, `m_four_mul_zeta`, `m_four_mul_zeta_neg_seven`,
    `m_one_eq`, `m_two_eq`, `m_four_eq`;
  - `zeta_one_sub_of_even`, `E_coeff_eq_two_div_zeta`, `E_coeff_one_eq_two_div_zeta`,
    `m_four_eq_E₄_coeff_one`, `m_four_eq_roots_E₈`.
- **Statement.**
  - `m(1)ζ(0) = −1`, `m(2)ζ(−1) = −1`, `m(4)ζ(−3) = 2`, `m(4)ζ(−7) = 1`, with
    `m(r) = 2ʳ(2ʳ − 1)` the order of the ψ-module extension group of §8.9 (1.54).
  - For even `k ≥ 4` and `n ≥ 1`, the `qⁿ`-coefficient of `E_k` is `(2/ζ(1 − k))σ_{k−1}(n)`.
  - `m(4) = (E₄)₁ = r_{E₈}(2) = 240`.
- **Classical link.** Our links reaching classical results:
  - `ζ(1 − k) = −B_k/k` (Euler) and the Eisenstein coefficients (Mathlib); `Θ_{E₈} = E₄` (Hecke,
    Witt; TauCeti).
  - Adams, *On the groups J(X) IV*: the image of `J` in `π₄ₛ₋₁ˢ` has order the denominator of
    `B₂ₛ/4s` (`24`, `240`), detected by the e-invariant `[memory]`. Our `m(2) = 12` is the complex
    e-invariant's half of `24` `[memory]`.
  - Our route: the unstable two-cell ψ-module extension group (1.54), read through Mathlib's
    Bernoulli values of `ζ`.
- **Could parallel.**
  - *E₈/Siegel base*: `240 = 2/ζ(−3)` is the `E₈` root count, the octonionic Hopf map's group,
    and the `E₄` coefficient. `E₈ ⊕ E₈` and `D₁₆⁺` (S44, S46) carry `480 = 4/ζ(−3)`.
  - *Celebration of number theorists*: Euler's `ζ(−1) = −1/12` (1749 `[memory]`) as the order of a
    homotopy extension.

### 1.64 Pre-λ rings generated by lines: a reusable home; ranks and the Mukai form (6 Dec 2026)

- **Status.** Lean, standard axioms.
  - `TauTrack/LambdaRing/Lines.lean` (namespace `TauTrack.LambdaRing`, S73-PLAN §8.17, Home):
    `IsLineGenerating` (`adams_adams`, `adams_mul`, `adamsRingHom`, `totalSeries_mul`,
    `lambda_mul`, `isLine_inv`, `quotient`, `lambdaHom`, `hom_ext`),
    `isLineGenerating_lineMonomial`, `isLambdaIdeal_span_mul`, `isLambdaIdeal_span_pow`,
    `liftLines`, `isLambdaSubring_eqLocus`, `fixedSubring`, `add_apply_mem_fixedSubring`,
    `mul_apply_mem_fixedSubring`, `totalSeries_sum_lines`, `sum_pow_mul_lambda_sum_lines`,
    `lambda_two_add`, `lambda_succ_add_of_isLine`.
  - `S73/HalfSpin.lean`: `rank`, `rank_lambda_of_rank_eq`, `rank_evenPart_spinor`,
    `rank_oddPart_spinor`, `rank_supertrace`, `rank_trace`, `coeff_eulerFactor`, `LambdaDimLE`,
    `eulerFactor_eq_trunc`, `eval_one_eulerFactor`, `eval_one_eulerFactor_sum_lines`,
    `eval_one_eulerFactor_spinor`.
  - `S73/MukaiPairing.lean`: `mukai`, `mukai_self`, `pfPair_act`, `actEven`, `mukai_actEven`,
    `bField`, `betaField`, `mukai_bField`, `mukai_betaField`, `bField_add`, `expB`,
    `bField_eq_mulEven`, `mukai_expB_self`, `hypE`, `hypF`, `mukai_hypE_hypF`, `eq_sum_hyp`.
- **Statement.**
  - In a pre-λ ring additively generated by a product-closed set of lines: `ψᵏ` is a ring map,
    `ψᵏψˡ = ψᵏˡ`, `λᵏ(ℓz) = ℓᵏλᵏz`, `((ℓ − 1)ᴺ)` is a λ-ideal, a ring map sending the lines to
    lines is a λ-map, and λ-maps agreeing on the lines agree. `ℤ[M]` is the universal case
    (`liftLines`). Equalisers of λ-maps, hence fixed points, are λ-subrings.
  - The rank `ℤ[S] → ℤ` is a λ-map to the binomial structure; `Λ^{even}V` and `Λ^{odd}V` of the
    genus-two class have rank 8 each.
  - For `z` with `λᵏz = 0` above `n`, the Euler factor is a polynomial whose value at `X = 1` is
    `ε(λ₋₁z)`.
  - On `Λ^{even}R⁴`, `⟨(r, a, s), (r′, a′, s′)⟩ = a ∧ a′ − rs′ − sr′` is even and `U⁴` over `ℤ`;
    `GL₄` scales it by `det`; B-field and β-transforms are isometries, `e^B` is null.
- **Classical link.** Our links reaching classical results:
  - Splitting-principle λ-rings and representation rings of tori (Grothendieck; Atiyah; Weibel)
    `[memory]`: line-generated is the torus case.
  - The Mukai pairing on `H^{even}` of an abelian surface is `U⁴`, with `e^{c₁(L)}` isometric
    (Mukai 1987) `[memory]`; Chevalley's spinor pairing on `Λ^{even}`; B-fields (Hitchin,
    Gualtieri) `[memory]`.
  - `#A(𝔽_q) = det(1 − F | H¹)`, the Euler factor at `1` (Weil) `[memory]`.
- **Could parallel.**
  - *Four curves*: `NS(E_i × E_i)` has rank 4; `e^{NS}` acts on `Λ^{even}` by B-fields, the line
    bundles of the four curves as isometries of `U⁴`.
  - *Genus two is orthogonal*: `Λ²R⁴` with `a ∧ a′` is the `(3, 3)` part; adding `Λ⁰ ⊕ Λ⁴` gives
    `(4, 4)`, the triality-symmetric `D₄`.
  - *Promotion*: `Lines.lean` depends only on TauCeti and Mathlib.

### 1.65 `NS(E_i × E_i)` as Hermitian matrices over `ℤ[i]`, and its Mukai lattice (6 Dec 2026)

- **Status.** Lean, standard axioms.
  - `S73/HermitianNS.lean` (S73-PLAN §8.18): `toFin6`, `pfPair_toFin6`, `IsNS`,
    `mem_hodgeClasses_iff`, `nsClass`, `eq_nsClass_of_isNS`, `pf_nsClass`, `pfPair_nsClass`,
    `curveClass`, `pf_curveClass`, `pfPair_curveClass`, `toFin6_classEx0`, `toFin6_class0xE`,
    `toFin6_classDiag`, `toFin6_classGraphI`, `transOf`, `pf_transOf`, `isNS_iff_orth`,
    `two_smul_eq_nsClass_add_transOf`, `realify`, `realify_mul`, `det_realify`, `herm`,
    `act_realify_nsClass`, `act_realify_transOf`, `act_realify_E0`, `orbit_classGraphI`.
  - `S73/MukaiNS.lean`: `IsAlgMukai`, `isAlgMukai_iff`, `mukaiVec`, `mukai_mukaiVec`,
    `algBasis_gram`, `det_algBasis_gram`, `mukai_expB_expB`, `mukai_expB_curveClass`,
    `fourCurves_expB_gram`, `bField_transVec`, `betaField_transVec`, `actEven_realify_transVec`,
    `mukai_actEven_realify_of_isUnit`, `twist`, `mukai_twist`, `twist_transVec`.
- **Statement.**
  - `NS(E_i × E_i) ≅ Herm₂(ℤ[i])`, `[[α, φ̄], [φ, β]] ↦ α[E × 0] + β[0 × E] + D_φ`, with
    `L²/2 = det H`. The curve `{(pz, qz)}` is `v v*`, `v = (p, q)`, and `C · C′ = N(pq′ − qp′)`.
  - `T(E_i × E_i) ≅ (ℤ[i], 2N) = NS^⊥`, and `2Λ² ⊂ NS ⊕ T ≠ Λ²`.
  - `g ∈ M₂(ℤ[i]) = End(A)` acts on `NS` by `H ↦ gHgᴴ`, on `T` by `det g`, with
    `det(realify g) = N(det g)`; the four curves are one `GL₂(ℤ[i])`-orbit.
  - The algebraic Mukai lattice `H⁰ ⊕ NS ⊕ H⁴ = T^⊥ ≅ U ⊕ U ⊕ ⟨−2⟩²` (discriminant `4`);
    `⟨e^B, e^C⟩ = −Pf(B − C)`; B- and β-fields from `NS`, `GL₂(ℤ[i])` and the diagonal twist
    preserve it and `T`.
- **Classical link.** Our links reaching classical results:
  - `NS(E × E)` as Hermitian forms over `End(E)` (Hayashida–Nishi 1965; Kani 2016) `[memory]`.
  - `T` of a singular abelian surface as a binary form (Shioda–Mitani 1974) `[memory]`.
  - `Herm₂(ℂ) ≅ ℝ^{1,3}` and `SL₂(ℂ) → SO⁺(1, 3)`; the Picard group `PSL₂(ℤ[i])` `[memory]`.
  - Mukai: `v(L) = e^{c₁(L)}`, `χ(F, G) = −⟨v(F), v(G)⟩`; Riemann–Roch `χ(L) = L²/2` `[memory]`.
- **Could parallel.**
  - *Four curves give everything*: the four curves are `v = (1, 0), (0, 1), (1, 1), (1, i)`, four
    null vectors of one orbit, and their Gram matrix is `N(det)` of pairs.
  - *The split*: `NS = U ⊕ (ℤ[i], −2N)`, the diagonal blocks and the `Hom` part, now as the
    diagonal and off-diagonal entries of `H`.
  - *Genus two is orthogonal*: `Λ²ℤ⁴ = U³` with the wedge pairing; `NS ⊕ T` is a `(1, 3) ⊕ (2, 0)`
    splitting of the `(3, 3)` space.
  - *Physics*: PHYSICS-LINKS A31.

### 1.66 One principal polarisation on `E_i × E_i`: Hermitian forms over `ℤ[i]` (6 Dec 2026)

- **Status.** Lean, standard axioms. `S73/PrincipalPolarisation.lean`: `shear`, `swap`,
  `shear_herm`, `swap_herm`, `exists_sq_le`, `exists_norm_le`, `exists_isUnit_herm_eq_one`,
  `curveClass_add_curveClass`, `principal_polarisation`, `pfPair_nsClass_class0xE`.
- **Statement.** Every positive definite binary Hermitian form over `ℤ[i]` of determinant `1` is
  `GL₂(ℤ[i])`-equivalent to the identity. So every class `L` of `E_i × E_i` with `L² = 2` and
  `L · [0 × E] > 0` is the image of the product polarisation `[E × 0] + [0 × E]` under an
  automorphism.
- **Classical link.** Hayashida–Nishi (1965): `E × E`, `E` with CM by the maximal order of
  `ℚ(√−m)`, contains a smooth genus-two curve iff `m ∉ {1, 3, 7, 15}` `[memory]`. Our theorem is
  the lattice half of `m = 1`; with ampleness and Weil's criterion (both `[memory]`), `E_i × E_i` is
  not a Jacobian.
- **Could parallel.**
  - *Genus two*: every period matrix of `E_i × E_i` is `Sp₄(ℤ)`-equivalent to `i·1₂`, on the
    diagonal where `χ₁₀` vanishes to order two (S73 §7.1) `[hand]`.
  - *Next*: `ℤ[ρ]` (`m = 3`, same reduction with `N ≤ α²/3`) and `ℤ[√−2]` (`m = 2`), where
    `[[2, 1 − √−2], [1 + √−2, 2]]` (minimum `2`, `[script]`) is a second class: a non-product
    principal polarisation and a genus-two curve.

### 1.67 A genus-two curve on `E_{√−2}²`; its elliptic curves are counted by `Θ_{D₄}` (6 Dec 2026)

- **Status.** Lean, standard axioms. `S73/GenusTwoCurve.lean` (S73-PLAN §8.19): `hermD`,
  `shearD_hermD`, `swapD_hermD`, `negD_hermD`, `H₂`, `exists_round`, `reduced_eq`,
  `exists_isUnit_hermD_eq`, `re_mul_H₂_mul_conjTranspose`, `mul_H₂_mul_conjTranspose_ne_one`,
  `productD`, `L₂`, `pf_L₂`, `principal_polarisation_two`, `principal_polarisation_two_witness`,
  `not_act_realifyD_L₂`, `pfPair_L₂_curveClassD`, `pfPair_L₂_curveClassD_even`,
  `pfPair_L₂_curveClassD_ne_one`, `pfPair_L₂_three_curves`, `qL`, `d4Vec`, `polar_d4Vec`,
  `det_d4Mat`, `toD4`, `norm_toD4`, `toD4_injective`, `exists_toD4_eq`, `ncard_qL_eq`,
  `ncard_qL_two`, `ncard_qL_two_mul`, `ncard_qL_odd`.
- **Statement.**
  - Unimodular positive definite binary Hermitian forms over `ℤ[√−2]` form two classes, `1` and
    `H₂ = [[2, 1 − √−2], [1 + √−2, 2]]`; `H₂` takes only even values, so no `g` has `gH₂gᴴ = 1`.
  - On `A = E × E`, `E = ℂ/ℤ[√−2]`: every principal polarisation is the product one or `L₂` up to
    automorphism, and `L₂ · C` is even for every elliptic curve through `0`, so never `1`.
  - `(Hom(E, A), f ↦ L₂ · f_*[E]) ≅ D₄`; the number of maps of degree `2m` is `r_{D₄}(2m) =
    24 σ_odd(m)` (TauCeti), the `q^m` coefficient of `2E₂(2τ) − E₂(τ)`.
- **Classical link.** Hayashida–Nishi `m = 2` (lattice half, and one curve) `[memory]`; the theta
  divisor is Bolza's `y² = x⁵ − x` (`|U(H₂)| = 48 = |GL₂(𝔽₃)|`, `[script]`; Torelli `[memory]`);
  `Θ_{D₄} = 2E₂(2τ) − E₂(τ)` (Jacobi, TauCeti); Kani's form `f ↦ deg f*θ` `[memory]`.
- **Could parallel.**
  - *Genus two is orthogonal*: `E × 0`, `0 × E`, `Δ` are three roots of `D₄`, and the `12` curves
    of degree `2` match the `12` non-central involutions of `GL₂(𝔽₃)`; `D₄` triality permutes the
    three `8`-dimensional representations of `Spin(8)` `[memory]`.
  - *Eta–zeta ladder*: the counting function of curves is an Eisenstein series of level `2`, next
    to the corpus's `E₂` and eta quotients of level `2`.
  - *S45 systole*: the Bolza surface maximises the genus-two systole (Jenni); here it is the theta
    divisor of `L₂`.
  - *Physics*: PHYSICS-LINKS A32.

### 1.68 `NS` of a CM square as an eigenspace (6 Dec 2026)

- **Status.** Lean, standard axioms. `S73/GenusTwoCurve.lean`: `vecD`, `realifyD`,
  `realifyD_mulVec_vecD`, `wedge`, `act_wedge`, `nsClassD`, `curveClassD`, `curveClassD_eq`,
  `act_realifyD_curveClassD`, `act_realifyD_nsClassD`, `pf_nsClassD`, `pfPair_nsClassD`,
  `pfPair_nsClassD_curveClassD`, `IsNSD`, `omegaD`, `act_omegaD`, `act_omegaD_iff`,
  `isNSD_nsClassD`, `eq_nsClassD_of_isNSD`, `isNSD_curveClassD`, `isNSD_neg_one_iff`,
  `nsClassD_neg_one`, `realifyD_neg_one`, `curveClassD_neg_one`.
- **Statement.** For `E = ℂ/ℤ[√d]` and any `d`: on `Λ²ℤ⁴`, `√d ∧ √d` acts by
  `(−d a₁₂, d² a₂₄, d a₂₃, d a₁₄, a₁₃, −d a₃₄)`; for `d ≠ 0` its `−d`-eigenspace is the set of
  Hermitian classes `nsClassD α β φ`, which contains every curve `u ∧ √d·u`
  (`= nsClassD (N p) (N q) (p̄q)`). `g ∈ M₂(ℤ[√d])` acts on curves by `(p, q) ↦ g(p, q)` and on
  classes by `H ↦ gHgᴴ`; `L · C = αN(q) + βN(p) − 2Re(φ p q̄)`. At `d = −1` this is 1.65.
- **Classical link.** `NS(E × E) ⊗ ℚ` as Hermitian forms over `End(E)` (Hayashida–Nishi; Kani)
  `[memory]`; the `(1, 1)`-classes as the `|d|`-eigenspace of `Λ²` of a CM endomorphism `[hand]`.
- **Could parallel.** *The split*: the eigenvalue `−d` part is `T ⊗ T̄` (Hodge, the cross terms)
  and the `d` part is `Λ²T ⊕ Λ²T̄` (the transcendental lattice), the two rings of the corpus as
  the two eigenvalues of one operator.

### 1.69 The Bolza period matrix: `Ω ∈ ℍ₂` over `ℚ(√−2)`, fixed by order eight (6 Dec 2026)

- **Status.** Lean, standard axioms. `S73/BolzaPeriod.lean` (S73-PLAN §8.20): `riemannForm`,
  `gramE`, `det_gramE`, `W`, `riemannForm_W`, `riemannForm_W_even`, `not_stable_plane`,
  `exists_stable_plane_productD`, `basisP`, `basisP_symplectic`, `basisQ`, `ω`, `embed`,
  `embed_W`, `bPer`, `aPer`, `Ω`, `bPer_mul_Ω`, `det_bPer_ne_zero`, `Ω_mem`, `gBolza`,
  `gBolza_H₂`, `gBolza_pow_four`, `act_realifyD_gBolza`, `bolzaLattice`, `realifyD_gBolza_basisP`,
  `bolzaSymp`, `bolzaSymp_mem`, `bolzaSymp_pow_four`, `bolzaLattice_eq`,
  `siegelAction_bolzaSymp`.
- **Statement.**
  - The Riemann form `E(u, v) = L₂ · (u ∧ v)` of `L₂` is unimodular, and `E(u, √−2 u) = L₂ · C_u`
    is even. In the basis `a₁ = (1 + √−2, √−2)`, `a₂ = (1, √−2)`, `b₁ = (1, 1)`, `b₂ = (−√−2, 1)` it
    is `J`, and the periods satisfy `aPer = bPer · Ω` with
    `Ω = (1/3)[[1 + 2i√2, −1 + i√2], [−1 + i√2, 1 + 2i√2]] ∈ ℍ₂`.
  - `[[0, 1], [1, √−2]]` is an automorphism of order eight of `(A, L₂)`; its symplectic matrix
    fixes `Ω`.
  - No hyperbolic plane of `E` (`E(u, v) = 1`) is `√−2`-stable, while for the product
    polarisation `E × 0` is one.
- **Classical link.** Igusa: `χ₁₀` vanishes exactly on the orbit of the diagonal `[memory]`, so
  `χ₁₀(Ω) ≠ 0` (numerically `≈ −4.43·10⁻⁵ − 5.72·10⁻⁶ i`, `[script]`); Bolza's curve is the only
  genus-two curve with an automorphism of order eight (Bolza 1887 `[memory]`).
- **Could parallel.**
  - *Genus two is orthogonal*: `bolzaSymp ∈ Sp₄(ℤ)` of order eight is, through
    `Sp(4) ≅ Spin(3, 2)`, an element of `SO(3, 2)` fixing a negative definite `3`-plane; its
    eigenvalues are primitive eighth roots.
  - *The split*: `χ₁₀` vanishes where theta sees only diagonal blocks; at `Ω` the cross term
    `Ω₁₂ = (−1 + i√2)/3` cannot be removed by `Sp₄(ℤ)`.
  - *S45 systole*: the same surface maximises the genus-two systole.

### 1.70 The arithmetic zeta function as an Euler product of Witt vectors (6 Dec 2026)

- **Status.** Lean, standard axioms. `Hub/ArithmeticZeta.lean`, `Hub/HasseWeilZeta.lean`,
  `Hub/LambdaPurity.lean`, `S62/TatePole.lean` (parameterised section), `S62/GaloisFrobenius.lean`,
  `Zeta12/GaloisFrobeniusRho.lean` (S75; account `docs/ZETA-TATE-CONSOLIDATION.md`).
- **Statement.**
  - A family `x_p ∈ W(R)` of big Witt vectors defines `arithmeticZeta x`, with Bell series
    `∏ₙ (1 − x_{p,n}Xⁿ)⁻¹` at `p`. Witt addition goes to the Dirichlet product, the Teichmüller
    vector `[pʲ]` to `ζ(s − j)`, and the ghost components are read off by the logarithmic
    derivative: `(ζ_{−x} ⋆ ∂_p ζ_x)(pⁿ) = w_n(x_p)`. For a scheme over `ℤ` they are the point
    counts over `𝔽_{pⁿ}`: `ℙⁿ`, `LG(N, 2N)`, `Spec 𝓞_K` (TauCeti's Dedekind coefficients), and an
    elliptic curve, where `ζ(E, s) = ζ(s)ζ(s − 1)/L(E, s)` and the Bell series at good `p` is
    TauCeti's `zetaFunction`.
  - Purity is stable under `λᵏ`: if every eigenvalue of `z` has `|γ|² = q^w`, then those of `λᵏ z`
    have `q^{kw}`. So Weil's RH for `E` gives local RH for `Hᵏ(Eⁿ) = λᵏ(n·H¹)`.
  - The Tate pole: `ζ(s − w)ᵃ L(χ, s − w)ᵇ L(f, s)ᶜ` has a pole of order exactly `a` at
    `s = w + 1` when `χ ≠ 1` and `f(it) > 0`.
  - A genuine arithmetic Frobenius `σ ∈ Gal(K/ℚ)` acts on `√−1` by `χ₋₄(p)` and on a cube root of
    unity by the `p`-th power, and sends the graph of `[ι]` to the graph of `[σι]`; this is the rule
    `frobClass`, `frobClassRho` of S62 and Zeta12.
- **Classical link.** Serre (1965) for `ζ_X(s) = ∏_x (1 − N(x)^{−s})⁻¹`; the dictionary between
  zeta functions over `𝔽_q` and `Λ`-rings (Grothendieck; Ramachandran 2015) is what the Witt form
  makes literal. Weil (1948) for the RH of curves; Deligne's weights for the stability under `λᵏ`.
  Tate (1965) for the pole; Dirichlet for `L(χ, 1) ≠ 0`.
- **Could parallel.**
  - *Dirichlet derivations*: `∂_p` reads ghost components, as `D_log` reads `Λ` from `ζ`.
  - *Central object*: every multiplicative function with Bell series of constant term 1 is
    `arithmeticZeta` of the Witt family of its Bell series (`eq_arithmeticZeta`); for
    `L(H²/ℚ(i))` by ideals that family's ghost components are the traces of the powers of
    Frobenius on `H²`.
  - *The parity*: the sign of `[−1]` on `λᵏ` is the parity of S49; purity tracks weight, parity
    tracks degree.

### 1.71 The ℓ-adic realisation of NS(E_i × E_i), and singular fibres up the tower (6 Dec 2026)

- **Status.** Lean, standard axioms. `S75/TateHom.lean`, `S75/GaussianCM.lean`,
  `S75/EtaleRealisation.lean` (a61e875); `S75/BadFibre.lean`, `S75/LagrangianFq.lean` (54478ef).
  Account `docs/ZETA-TATE-CONSOLIDATION.md` §6.4, §9.
- **Statement.**
  - `T_ℓ` is a functor on isogenies (`tateHom`, additive, `tateHom_comp`), Galois-equivariant for
    maps defined over the base (`tateHom_galois_comm`). For `[i]` on `y² = x³ − x` over `L ∋ ι`:
    `ρ_ℓ(σ) T_ℓ[α]_ι = T_ℓ[α]_{σι} ρ_ℓ(σ)` (`tate_gaussCM_galois`).
  - The realisation `cl : NS(E × E) → ℤ_ℓ² × End(T_ℓ E)` is injective and Galois-equivariant
    (`cycleClass_galClass`), so over `ℚ̄` the Tate classes of `E_i × E_i` are those with
    `Gal(ℚ̄/ℚ)`-fixed realisation, of rank 3, the pole order of `L(H², s)` at 2
    (`tate_EiEi_rat_etale`). The class-level Galois rule of S62 is now a theorem.
  - A singular cubic over `𝔽_q` has trace `a_qⁿ` over `𝔽_{qⁿ}` (`1`, `0`, `(−1)ⁿ`), so
    `ζ(E, s)` of 1.70 is the zeta function of the integral model at every prime and every `n`
    (`logDeriv_hasseWeilZeta_pow`). `#LG(N, 2N)(𝔽_q) = ∏ (q^k + 1)` over every finite field.
- **Classical link.** Silverman *AEC* III.7–III.8 (`T_ℓ`, `End(E) ⊗ ℤ_ℓ ↪ End(T_ℓ E)`, Weil
  pairing); Deuring (CM); Tate (1966). The singular fibres: *AEC* III.2.5, VII.5. Dickson (1901),
  Chevalley (1955) for `LG`. Our link to the classical: the realisation is read on `ℤ² ⊕ End(E)`,
  the Künneth form of `H²_ét(E × E)(1)` restricted to algebraic classes, without étale cohomology.
- **Could parallel.**
  - *The split*: the realisation is the identity on the diagonal blocks `E × 0`, `0 × E` and
    carries all the Galois action in the cross term `End(E)`, as theta and Hodge divide in S45.
  - *`E_ρ × E_ρ`*: the same three files once a `ℤ[ρ]` CM action exists; then
    `tate_ErEr_rat_frob` becomes a statement about `ℓ`-adic realisations too.
  - *Nonsplit node and the parity*: a nonsplit node has `H¹` of rank one with Frobenius `−1`, so
    its trace `(−1)ⁿ` is the quadratic character of the tower; to be compared with the sign
    `(−1)^F` of S49 on the degenerate fibre.

### 1.72 The explicit formula on Witt families; Weil's criterion over 𝔽_p in point counts (6 Dec 2026)

- **Status.** Lean for the function-field part, standard axioms: `S75/WeilPencil.lean`. The rest is a check against
  PaperLib's `IsSelbergClass.weilExplicitFormula` (account `docs/ZETA-TATE-CONSOLIDATION.md` §7.3).
- **Statement.**
  - The generalised von Mangoldt function of an arithmetic zeta is its ghost map weighted by `log p`:
    `Λ(pⁿ) = log p · w_n(x_p)`, which is `log p · #X(𝔽_{pⁿ})` for a scheme. PaperLib's Euler-product axioms are the
    condition that `F` comes from a Witt family.
  - The prime side is additive in the Witt family, and the Tate twist `[p^j]` is the test-function twist `u ↦ u·e^{jx}`.
    So the explicit formula of a cellular scheme follows from that of `ζ`, and Poincaré duality `n_{d−j} = n_j` is its
    symmetry `u(x) ↔ u(−x)`.
  - Over `𝔽_p`, the Frobenius pencil is the Toeplitz form `p^{min(i,j)} t_{|i−j|}`, `t_d = p^d + 1 − #E(𝔽_{p^d})`.
    RH for `E mod p` holds iff that form is positive semidefinite (`weil_countToeplitz_nonneg_iff`), and it is
    (`countToeplitz_nonneg`).
- **Classical link.** Weil (1952): the explicit formula and the criterion over number fields and function fields alike.
  Carathéodory–Toeplitz for positive Toeplitz forms. Bombieri (2000) for the converse. Our links reach Weil's criterion
  over `𝔽_p` (through the Siegel-index pencil and T1's ghost components) and Poincaré duality.
- **Could parallel.**
  - *The parity*: the explicit formula is a supertrace (Lefschetz signs in `[1] + [p] − y_p`), and positivity holds for
    each weight piece with its sign removed: `(−1)^F` of S49.
  - *The central object*: for `L(H²/ℚ(i))` by ideals, the Witt family's ghost components are traces of Frobenius on
    `H²`, so its explicit formula has the `H²` point counts as prime side.
  - *RH as an input*: with RH as a hypothesis, Weil positivity for `ζ` and for every cellular scheme follows from E1
    (built in 1.76). The owner keeps Alpöge's proof of RH out of the chain for now (6 Dec 2026).

### 1.73 The stabiliser of Bolza's `Ω` is `GL₂(𝔽₃)`, by reduction at a split prime (6 Dec 2026)

- **Status.** Lean, standard axioms. `S73/BolzaStabiliser.lean` (S73-PLAN §8.21): `K`,
  `mul_H₂_iff`, `unitaryH₂`, `redP`, `redPbar`, `redPbar_star`, `reduce`, `reduce_injective`,
  `reduce_surjective`, `unitaryEquiv`, `card_unitaryH₂`, `toSymp`, `toSymp_mul`, `toSymp_gBolza`,
  `gram_realifyD`, `toSymp_mem_iff`, `siegelAction_toSymp`, `Ws`, `Ws_eq`, `Ws_mul_Ws`,
  `commute_Ws_of_fixed`, `toSymp_gOf`, `stabΩ`, `mem_stabΩ_iff`, `stabEquiv`, `card_stabΩ`,
  `bolzaSymp_mem_stabΩ`.
- **Statement.**
  - The unitary group `U(H₂) = {g ∈ GL₂(ℤ[√−2]) | g H₂ gᴴ = H₂}` of the even unimodular Hermitian
    form maps isomorphically onto `GL₂(𝔽₃)` by `√−2 ↦ −1`; it has `48` elements.
  - `g ↦ toSymp g` is an isomorphism of `U(H₂)` onto the stabiliser of `Ω` in `Sp₄(ℤ)` (TauCeti's
    `siegelAction`), and that stabiliser is the centraliser of `Ws = toSymp(√−2)`, `Ws² = −2`.
  - Hence `Stab_{Sp₄(ℤ)}(Ω) ≅ GL₂(𝔽₃)`, of order `48`.
- **Classical link.** Bolza (1887): `Aut(y² = x⁵ − x) ≅ GL₂(𝔽₃)`, order `48`, the largest in
  genus two `[memory]`, through Torelli `Aut(C) ≅ Aut(Jac C, Θ) = Stab(Ω)` `[memory]`. Minkowski:
  reduction modulo `3` is injective on finite subgroups of `GL_n(ℤ)` `[memory]`; here the `D₄`
  roots of 1.67 make it explicit.
- **Could parallel.**
  - *Split primes*: modulo a split prime of `ℚ(√−d)` a unitary group becomes `GL_n`, modulo an
    inert one a finite unitary group; the same dichotomy decides the Euler factors of
    `L(H²/ℚ(i))` at split and inert primes (1.59).
  - *Genus two is orthogonal*: `GL₂(𝔽₃)` modulo `±1` is `S₄`, the rotation group of the
    octahedron, inside `SO(3)` of a negative definite `3`-plane of `Spin(3, 2)`.
  - *Centralisers*: the stabiliser is the centraliser of `√−2`, as `End` of a CM abelian variety
    is the centraliser of its CM field.

### 1.74 Theta constants at Bolza's `Ω`: the split and ten non-vanishings (6 Dec 2026)

- **Status.** Lean, standard axioms. `S73/BolzaTheta.lean` (S73-PLAN §8.22): `Θ`,
  `Θ_eq_jacobiTheta₂`, `norm_Θ_sub_core_le`, `θ₂`, `splitEquiv`, `θ₂_split`, `θ₂_swap`, `qB_le`,
  `qB_ge`, `norm_θ₂_sub_one_lt`, `θ₂_ne_zero₀₀`, `θ₂_ne_zero₁₁`, `θ₂_ne_zero₁₀`, `θ₂_ne_zero₀₁`,
  `evenChar`, `exists_evenChar_iff`, `θ₂_evenChar_ne_zero`, `thetaChi10_ne_zero`, `θ₂_zero_Ω`,
  `θ₂_zero_eq_siegelTheta`, `siegelTheta_intLattice_Ω_ne_zero`.
- **Statement.**
  - At `Ω = [[α, β], [β, α]]` with `Im(α ± β) > 0`, for every real characteristic,
    `θ[a; b](Ω) = Θ[c₁; d₁](τ₁) Θ[c₂; d₂](τ₂) + Θ[c₁ + ½; d₁](τ₁) Θ[c₂ + ½; d₂](τ₂)`, where
    `τ₁ = 2(α + β)`, `τ₂ = 2(α − β)`, `c₁, c₂ = (a₁ ± a₂)/4` and `d₁, d₂ = (b₁ ± b₂)/2`.
  - At Bolza's `Ω` the ten even theta constants are non-zero; `‖θ[0; b](Ω) − 1‖ < 1/2` for every
    real `b`; and `−2⁻¹⁴ ∏ θ_m(Ω)² ≠ 0`.
  - `θ₀₀(Ω) = θ(2√−2) θ((4 + 2√−2)/3) + θ₂(2√−2) θ₂((4 + 2√−2)/3)`, and `θ[0; 0]` is the
    degree-two theta series of the lattice `ℤ`.
- **Classical link.** Igusa: `χ₁₀ = −2⁻¹⁴ ∏ θ_m²` `[memory]`, so this is a second proof route to
  `χ₁₀(Ω) ≠ 0` (1.69). The split is the theta formula of the `(2, 2)`-isogeny from the Jacobian to
  `E_{α+β} × E_{α−β}` on the Humbert surface `H₄` `[memory]`.
- **Could parallel.**
  - *The split*: `siegelTheta_fromBlocks` says theta sees diagonal blocks; `θ₂_split` is its
    index-two form. An off-diagonal `β` becomes diagonal on the sublattice `u ≡ v (mod 2)`, at the
    cost of a second product from the odd coset.
  - *The parity*: the ten even characteristics are the even spin structures. `|θ_m(Ω)|` takes two
    values, on six and four characteristics, the orbits of `GL₂(𝔽₃)` (1.73); in Lean in 1.77.
  - *Four curves*: the Jacobian splits onto `E_{α+β} × E_{α−β}`, both `E_{√−2}`; compare the four
    curves on `E_i × E_i`.

### 1.75 Poles and values: Tate classes in `H⁰`, Selmer classes in `H¹` (6 Dec 2026)

- **Status.** Both instances are in Lean with standard axioms; the framing that joins them is a reading.
  - `H¹` side: `GaloisSelmer/ZetaLoop.lean` (S74 §3l; 33bc45a, bd5b5df, 07499ea): `zetaLoop_five_four_nine`,
    `zetaLoop_eleven_four_fiftySeven`, `charLocalRes_ne_zero_of_mem_strict_five_four_nine`,
    `NewformRep.ribet_class_ramified_five_four_nine` and their `61` siblings.
  - `H⁰` side: S75's `tate_EiEi_rat_etale` (1.71).
- **Statement.**
  - (`H¹`) Take `r = ζ(−3) = 1/120` and `ψ = ω^{1−k} = ω⁻³` (`k = 4`), for `5.4.a.a` mod 13 and `11.4.a.a` mod 61.
    The Selmer group of `κ(ψ)` that is zero at every place of `S` has `ℓ^{v_ℓ(r)} = 1` element. The one strict at `ℓ`
    and free at `q` has `ℓ^{v_ℓ((q⁴ − 1) r)} = ℓ`. Every nonzero class of the second restricts nonzero to `q`, so the
    Ribet class of `ρ_f` is ramified at its level.
  - (`H¹`, primitive part nonzero; S74 §3m, `RibetDelta.lean`, 2405d8b) For `Δ` mod 691, with `ζ(−11) = 691/32760`, the
    Ribet class of `ρ_Δ` is a nonzero class of `H¹(G_{ℚ,{691}}, k(ω⁻¹¹))` that is zero at 691. So `#Sel ≥ 691^{v₆₉₁}`.
    Read backwards, Herbrand's step gives a nonzero `ω⁻¹¹`-part of `Hom(Cl(ℚ(μ₆₉₁)), k)`. That is Ribet's theorem at
    691, and the Stickelberger scalar vanishes there.
  - (`H⁰`) For `E_i × E_i` over `ℚ`, the Galois-fixed part of the `ℓ`-adic realisation of `NS` has rank 3. That is the
    order of the pole of `L(H², s)` at `s = 2` (S62, 1.71).
- **The reading.** These are one conjecture read in two degrees. For a Galois representation `V`:
  - `H⁰(ℚ, V) = Hom(1, V)` counts invariants, and Tate matches its rank with the order of a pole;
  - `H¹_f(ℚ, V) = Ext¹_f(1, V)` counts extensions, and Bloch–Kato match its size with a special value;
  - in the comodule language of 1.53 these are `Hom` and `Ext¹`.

  Relaxing a place `q` adds `#H⁰(ℚ_q, κ(ψ⁻¹ω))` by local duality. That is the residual form of the dual Euler factor
  (here `1 − q⁴`). In both examples it carries the whole `ℓ`, because `ℓ ∤ B₄`.
- **Classical link.**
  - Poles and cycles: Tate (1965).
  - The order formula: Bloch–Kato (1990, Tamagawa numbers); Mazur–Wiles (1984): the `ω^{1−k}`-part of the class
    group of `ℚ(μ_ℓ)` and the `ℓ`-part of `ζ(1 − k)`.
  - Its two directions: Herbrand (1932) and Ribet (1976); `Δ` mod 691 is Ribet's example, from Ramanujan's (1916)
    congruence.
  - Euler factors at relaxed places: Greenberg's imprimitive Selmer groups `[memory]`.
  - The congruence `q^k ≡ 1`: Billerey–Menares.

  Our links reach this formula in two instances, primitive and imprimitive. The Selmer groups are computed from units,
  Herbrand is applied through Stickelberger, one place is relaxed (an auxiliary place over `2` for the primitive group),
  and neither Poitou–Tate nor Iwasawa theory is used. They also reach the ramification of Ribet's class at the level
  (Ribet 1976, prime level) from `NewformRep`, without Fontaine–Laffaille.
- **Could parallel.**
  - *Weight `k`*: the same template for even `k`, `ℓ > k + 1`, a prime `q` with `q^k ≡ 1` and `ℓ ∤ B_k`, once a
    Kummer line exists. Where `ℓ ∣ B_k` the primitive group is nonzero and Ribet's converse enters. Done for
    `k = 12`, `ℓ = 691` (lower bound). Next in line: `k = 16`, `ℓ = 3617` (`B₁₆ = −3617/510`), and `k = 18`,
    `ℓ = 43867` (`B₁₈ = 43867/798`). They need the congruences of the level-one cusp forms `ΔE₄` and `ΔE₆` with
    `E₁₆` and `E₁₈`.
  - *The upper bound*: `#Sel ≤ 691` needs Mazur–Wiles or an Euler system (cyclotomic units, Thaine–Kolyvagin–Rubin).
    Neither is in the libraries.
  - *Degree two*: Bloch–Kato at the edge `s = 2` for `H²(E_i × E_i)`, where `H⁰ ≠ 0`, puts the Tate classes into the
    leading term through a regulator. S62's pole and S75's realisation would be the inputs; `E_ρ × E_ρ` likewise.
  - *The split*: in both degrees the arithmetic sits in a cross term. For the Tate classes it is `Γ_i` in `End(E)`; for
    the Selmer classes it is the off-diagonal entry `*` of the lattice `(1 *; 0 ω³)`.

### 1.76 The explicit formula on Witt families: twist, duality, positivity (6 Dec 2026)

- **Status.** Lean, standard axioms (605c7d7): `S75/WittVonMangoldt.lean`, `S75/ExplicitFormula.lean`,
  `S75/CellularExplicit.lean`. Two inputs are named and are not proved here: E1 for `ζ`
  (`ZetaExplicitFormula`, since proved on our pin in `S75/ArchCompare.lean`; the citation copy `S75/PaperLibZeta.lean`
  was deleted on 8 Dec 2026) and Mathlib's `RiemannHypothesis`, as a hypothesis. Account `docs/ZETA-TATE-CONSOLIDATION.md` §7.4.
- **Statement.**
  - *The logarithmic derivative at `p` is local*: for multiplicative `f, g` with `g ⋆ f = 1`, `g ⋆ D_{v_p} f` is the
    local factor at `p` of `bell_p(g) · θ bell_p(f)`. So `Λ_x = ζ_x⁻¹ ⋆ D_log ζ_x` lives on prime powers, with
    `Λ_x(pᵏ) = log p · w_k(x_p)`. For `ζ(E, s)` that is `log p · #(E mod p)(𝔽_{pᵏ})`, at every prime.
  - *The Tate twist is a character*: `u ↦ u·e^{jx}` shifts `û` by `j`. So the explicit formula of
    `ζ_X = ∏_i ζ(s − e_i)` is the sum of `ζ`'s, with prime side `Λ_X`, the point counts.
  - *Poincaré duality is `x ↦ −x`*: an involution of the cells with `e(σi) + e(i) = d` makes the mirrored prime term
    `m^{−d} Λ_X(m)` (`ℙⁿ`, `LG(N, 2N)`).
  - *Positivity is a square*: on `Re s = 1/2`, `(u ⋆ ũ)^ = |û|²`. Under RH each zero contributes `m_ρ |û(ρ)|² ≥ 0`, so
    `W(u ⋆ ũ) ≥ 0` (`weil_positivity`).
- **Classical link.** von Mangoldt (1895) for `−ζ′/ζ = L(Λ)`; Weil (1949) for point counts as the logarithmic
  derivative; Weil (1952) for the explicit formula and its positivity; Rudnick–Sarnak (1996) for the Selberg-class form
  PaperLib proves. Our links reach Weil's positivity from RH, and reach Poincaré duality as the symmetry of the formula.
  The locality lemma is the Euler product read on logarithmic derivatives.
- **Could parallel.**
  - *Discharging E1*: TauCeti proves the first Riesz explicit formula for `ζ`, Dirichlet `L` and Dedekind zeta
    unconditionally (`rieszRemainder_one_eq_riemannZetaRieszZeroSide`), and `RH ⟺` window bounds on its remainder.
    Built from it: Weil's form for `ζ` and `ζ_K`, all test functions (1.79, route B′); PaperLib's form for `ζ` (1.81).
  - *The local model*: over `𝔽_p` the same three moves (twist, duality, square) are 1.72's Toeplitz form; there the
    zeros are finitely many and the square is `|Σ cᵢ αⁱ|²`.
  - *The parity*: `Λ_E = Λ_{[1]} + Λ_{[p]} − Λ_{y_p}`, the Lefschetz signs; positivity is for each weight piece with
    its sign removed (1.72).

### 1.77 The theta transformation law in modulus form; six and four at Bolza's `Ω` (6 Dec 2026)

- **Status.** Lean, standard axioms. `S73/BolzaThetaTransform.lean` (S73-PLAN §8.23):
  `summable_thTerm2`, `norm_θ₂_congr`, `θ₂_transl`, `θ₂_rot`, `siegelAction_J1`, `θ₂_J1`,
  `det_im_siegelAction`, `thetaInv`, `Covariant`, `Covariant.mul`, `covariant_transl`,
  `covariant_rot`, `covariant_J1`, `bolzaSymp_word`, `covariant_bolza`, `σB_evenZ`,
  `thetaAbs_orbit_six`, `thetaAbs_orbit_four`, `re_mul_conj_pos`, `thetaAbs_three_lt_zero`,
  `thetaAbs_eq_iff`.
- **Statement.**
  - On the Siegel space of degree two, with `τ = Ω₁₁`:
    `θ[a; b](Ω + B) = e^{iφ} θ[a; b + Ba + diag B](Ω)` (`φ` real), `θ[a; b](UΩUᵀ) = θ[Uᵀa; U⁻¹b](Ω)`
    and `θ[a; b](J₁ · Ω) = (−iτ)^{1/2} e^{πi a₁b₁/2} θ[(b₁, a₂); (−a₁, b₂)](Ω)`.
  - `det(Im Ω) |θ[a; b](Ω)|⁴` is carried along by each of the three, and so by their products,
    with the characteristic moved by an explicit map.
  - At Bolza's `Ω`, `|θ_m(Ω)|` is constant on the six characteristics
    `[00; 00], [00; 10], [00; 01], [10; 01], [01; 10], [11; 00]` and on the four
    `[00; 11], [10; 00], [01; 00], [11; 11]`; the two values differ, so the level sets of `|θ_m(Ω)|`
    are exactly the two orbits.
  - In Lean in 1.78: `θ_m(Ω)⁴/θ₀₀(Ω)⁴` is `±1` on the six and `±i/2` on the four, so the two
    moduli are in ratio exactly `2^{−1/4}`.
- **Classical link.** Igusa's theta transformation formula (1964; Mumford, *Tata Lectures on
  Theta I* `[memory]`), here without its eighth root of unity, with Jacobi's inversion as the
  one-variable engine of `J₁`. The octahedral symmetry of Bolza's curve (1887 `[memory]`) on its
  thetanullwerte; Thomae's formula `[memory]` predicts the ratio `1/2` of fourth powers between the
  four pairs of opposite faces of the octahedron and the six other splittings of its vertices
  `[hand]`. Our links reach the orbit pattern of the thetanullwerte at the most symmetric genus-two
  curve, with the two values proved distinct.
- **Could parallel.**
  - *The parity*: the ten even characteristics are the even spin structures (1.74); the symmetry
    group equalises `|Z_δ|` within an orbit (PHYSICS-LINKS A34).
  - *The split*: at `[00; 00]` and `[00; 11]` the two orbits are `P + Q` and `P − Q`, the diagonal
    and odd-coset products of 1.74's split, and the distinctness is `4 Re(PQ̄) > 0`.
  - *`χ₁₀` in modulus*: `σ` permutes the even characteristics, so the product of the ten
    `thetaInv_m^{1/2}` is `2¹⁴ det(Im Ω)⁵ |χ₁₀(Ω)|` `[hand]`, the invariant modulus of `χ₁₀` (1.69).
    The same template (`det(Im Ω)^{k/2}|f|`) applies to every Siegel modular form of weight `k`.

### 1.78 The two theta orbits at Bolza's `Ω`: `θ₀₀⁴ = 2i θ[00; 11]⁴` (6 Dec 2026)

- **Status.** Lean, standard axioms. `S73/BolzaThetaRatio.lean` (S73-PLAN §8.24): `th4_congr`,
  `Cov4`, `Cov4.mul`, `cov4_transl`, `cov4_rot`, `cov4_J1`, `cov4_bolza`, `εB_evenZ`,
  `det_siegelFactor_bolzaSymp`, `θv_pB`, `θv_pS`, `θv_split`, `quartic_two_cases`,
  `im_mul_conj_neg`, `sq_ne_of_im_neg`, `θv_zero_pow_four`, `θv_pow_four_table`,
  `thetaAbs_six_four`, `thetaChi10_sq`. The values themselves (not only fourth powers): 1.80.
- **Statement.**
  - For integer characteristics, `θ[m]⁴(M · Ω) = ±det(CΩ + D)² θ[σ m]⁴(Ω)` for translations,
    rotations and `J₁`, with explicit signs; signs and factors compose along words.
  - At Bolza's `Ω`, `θ[00; 00]⁴ = 2i θ[00; 11]⁴`, and `θ_m⁴/θ[00; 00]⁴` is `1` on `[00; 10]`,
    `[00; 01]`, `[10; 01]`, `[01; 10]`, `−1` on `[11; 00]`, `i/2` on `[10; 00]`, `[01; 00]` and
    `−i/2` on `[00; 11]`, `[11; 11]`. So `|θ|⁴` on the six is twice `|θ|⁴` on the four.
  - `(−2⁻¹⁴ ∏ θ_m(Ω)²)² = −2⁻³² θ[00; 00](Ω)⁴⁰`.
- **Classical link.** Thomae's formula `[memory]` predicts the ratio `1/2` from the branch points
  (1.77, `[hand]`); our links reach it without Thomae, from the symmetry, the split and one
  inequality. The fourth-power transformation formula is Igusa's (1964 `[memory]`), with its signs
  made explicit.
- **Could parallel.**
  - *Genus one*: at `τ = i`, `S` gives `θ₂ = θ₄` and Jacobi's identity gives `θ₃⁴ = 2θ₄⁴`
    `[hand]`: the same shape, symmetry within orbits and one relation across them.
  - *The split*: the relation across the orbits is `PQ = RS`. The product of the two cross terms
    equals the product of the two diagonal terms, a quadratic identity of 1.74's split.
  - *`χ₁₀`*: at a point with a large stabiliser Igusa's product collapses to one theta constant;
    the other CM points of §8.20's list (`m = 5, 6, 7, 15`) are the next places to look.

### 1.79 The zeros are eigenfunctions, the primes are point sources: Weil from Riesz (6 Dec 2026)

- **Status.** Lean, standard axioms. `S75/WeilLaplacian.lean`, `S75/RieszWeil.lean`: `weilLap`, `greenKernel`,
  `integral_cexp_mul_weilLap`, `integral_greenKernel_mul_weilLap`, `rieszWeight`, `rieszWeight_neg`,
  `integral_rieszWeight_mul_weilLap`, `cexp_mul_max_eq_greenKernel`, `zeroSide_eq_of_riesz`, `zeta_rieszWeil`,
  `dedekindXi`, `dedekindXi_one_sub`, `dedekind_rieszWeil`, `zeta_weil_positivity`, `dedekind_weil_positivity`;
  `S75/DedekindWitt.lean`: `normCoeff_vonMangoldt_prime_pow` (`Λ_K(pᵏ) = log p · w_k`, Spec 𝓞_K). No named input;
  RH and `DedekindERH K` are hypotheses, for positivity only. Account `docs/ZETA-TATE-CONSOLIDATION.md` §7.5.
- **Statement.**
  - In `x = log y`, `L = D² − 1/4` is `y² d²/dy²` conjugated by `y^{1/2}`. `L e^{(ρ−1/2)x} = −ρ(1 − ρ)e^{(ρ−1/2)x}`,
    and on the line `ρ(1 − ρ) = 1/4 + γ²`: the zeros are eigenfunctions of `L` with eigenvalue `s(1 − s)`.
  - `k(t) = 2 sinh(t/2)·1_{t ≥ 0}` is the Green kernel of `L`, and the first Riesz ramp is
    `e^{−x/2}(e^x/n − 1)₊ = n^{−1/2} k(x − log n)`: each prime power is a point source at `log n`.
  - TauCeti's Riesz formula weights each zero by `1/(ρ(1 − ρ))`, the inverse eigenvalue. Applying `L` to both sides
    (against a test function) gives Weil's explicit formula,
    `Σ_ρ m_ρ û(ρ) = −Σ_n Λ(n) n^{−1/2}(u(log n) + u(−log n)) − ∫ e^{−|x|/2} E(e^{|x|}) (L u)(x) dx`. The zero weight
    is even by `ρ ↦ 1 − ρ`, so one formula on `x ≥ 0` covers all of `ℝ`.
  - The same for `ξ_K = s(s − 1)Λ_K`, every number field `K`, with `Λ_K(n) = Σ_{N𝔞 = n} Λ(𝔞)` and the
    Euler–Kronecker constant in `E_K`. `Λ_K(pᵏ) = log p · w_k(x_p)` for the Witt vector of `Spec 𝓞_K`: the prime
    side is `log p` times the points of `Spec(𝓞_K/p)_red` over `𝔽_{pᵏ}`.
- **Classical link.** Riemann (1859), von Mangoldt (1895), Landau (1908, 1918) for the Riesz-type formula; Dedekind
  (1871, 1877) and Hecke (1917) for `ζ_K` and `ξ_K(1 − s) = ξ_K(s)`; Weil (1952). The eigenvalue `s(1 − s)` of `y^s` is
  Maass's and Selberg's `λ = 1/4 + r²`. Our links reach Weil's explicit formula for `ζ` and `ζ_K` as theorems, by a
  Sturm–Liouville computation from a Riesz formula. ERH for `ζ_K` remains open, as RH does.
- **Could parallel.**
  - *Selberg's trace formula*: there the eigenvalues `1/4 + r²` are those of a Laplacian on `Γ\ℍ` and the point sources
    are closed geodesics, weighted `ℓ/(2 sinh(ℓ/2))` (Hejhal `[memory]`). Here the same `L` on the line has the zeros
    as eigenfunctions and the primes as sources, weighted `log p · p^{−k/2}`, with `2 sinh` as the kernel itself.
  - *The parity*: the archimedean integral is one pairing with `L u`. The pole terms at `0, 1` (the `H⁰`, `H²` pieces)
    and the gamma factor enter together; splitting them back into `û(0) + û(1)` and the digamma kernel is PaperLib's
    form (built: 1.81, account §7.6).
  - *Witt families*: `zeroSide_eq_of_riesz` needs only a Riesz formula. For `ζ_X` of a cellular `X` the twist of 1.76
    moves the strip, so the generic step would need a shifted strip (`j < Re ρ < j + 1`).

### 1.80 The ten theta values at Bolza's `Ω`: one number times eighth roots (6 Dec 2026)

- **Status.** Lean, standard axioms. `S73/BolzaThetaValues.lean` (S73-PLAN §8.25): `th2_congr`,
  `Cov2`, `Cov2.mul`, `cov2_transl`, `cov2_rot`, `cov2_J1`, `cov2_bolza`, `kB_evenZ`,
  `θv_sq_pB`, `ℓ10_eq`, `ℓ11_eq`, `ne_neg_of_near`, `re_mul_nonneg`, `re_ge_of_polar`,
  `θv_values`, `κ_sq`, `θv_three`.
- **Statement.**
  - For integer characteristics, `θ[m]²(M · Ω) = i^{k(m)} det(CΩ + D) θ[σ m]²(Ω)` for
    translations, rotations and `J₁`, with explicit exponents that add along words.
  - At Bolza's `Ω`, with `ζ = e^{πi/4}` and `κ = 2^{−1/4} e^{−πi/8}`:
    `θ[00; 10] = θ[00; 01] = θ[10; 01] = θ[01; 10] = θ[00; 00]`, `θ[11; 00] = ζ θ[00; 00]`,
    `θ[00; 11] = κ θ[00; 00]`, `θ[10; 00] = θ[01; 00] = ζκ θ[00; 00]`,
    `θ[11; 11] = iκ θ[00; 00]`.
  - The sign test: `‖x − ℓ‖ < ‖ℓ‖` and `Re(y ℓ̄) ≥ 0` exclude `x = −y`.
- **Classical link.** The values of the ten even theta constants at Bolza's point up to a common
  factor; Thomae's formula `[memory]` gives them up to sign from the branch points. Our links
  reach them with the signs, from the law for `θ²` (Igusa 1964 `[memory]`, made explicit), the
  split and six inequalities. `2^{−1/4}` between the orbits is genus one's `θ₂(i)/θ₃(i)`.
- **Could parallel.**
  - *Igusa's eighth root `κ(M)`*: the full law for `θ` carries an eighth root of unity; here its
    square is exact and the root is fixed by inequalities at one point. The same test could fix
    `κ(M)` for `M ∈ Stab(Ω)` from the values.
  - *Chowla–Selberg*: one transcendental number `θ₀₀(Ω)` remains; the CM by `ℤ[√−2]`
    (S73-PLAN §8.19) is the route to it.

### 1.81 The trivial zeros are eigenfunctions too: PaperLib's archimedean term from ours, for `ζ`, `ζ_K`, `L(s, χ)` and class group `L(s, χ)` (6 Dec 2026)

- **Status.** Lean, standard axioms. Three files:
  - `S75/ArchFourier.lean`: `critFourier`, `norm_critFourier_le`, `integral_critFourier_mul_cexp`,
    `one_div_two_pi_mul_integral_critFourier_div_add`, `zetaArchKernel_eq_tsum`, `hasSum_zetaArchSide`;
  - `S75/ArchByParts.lean`: `integral_Ioi_mul_weilLap_even`, `hasSum_rieszArch_zetaRieszMain`,
    `zetaPoleSide_eq_integral`, `hasSum_neg_log_two`;
  - `S75/ArchCompare.lean`: `zetaPoleSide_add_zetaArchSide`, **`zetaExplicitFormula : ZetaExplicitFormula`**,
    `weil_positivity_of_riemannHypothesis`.

  The cellular formulas of 1.76 (`cellular_explicitFormula`, `ℙⁿ`, `LG(N, 2N)`) no longer take E1 as a hypothesis.
  Account `docs/ZETA-TATE-CONSOLIDATION.md` §7.6.
  - For `ζ_K` (account §7.7):
    - `S75/ArchGamma.lean`: `gammaArchKernel`, `hasSum_gammaArchSide`, which covers one factor `Γ(λs + μ)` for any
      `λ > 0`, `μ ≥ 0`;
    - `S75/ArchByPartsDedekind.lean`: `hasSum_rieszArch_dedekindRieszMain`, `rieszArch_add`, `rieszArch_log`;
    - `S75/DedekindOrigin.lean`: `logDerivFinitePart_dedekindZetaC_zero`, `logDeriv_dedekindXi_zero_add_one`;
    - `S75/ArchCompareDedekind.lean`: `dedekindArchKernel`, **`dedekindExplicitFormula : DedekindExplicitFormula K`**,
      `dedekind_weil_positivity_paperLib` (ERH a hypothesis).
  - For `L(s, χ)`, `χ ≠ 1` primitive, real or complex (account §7.8):
    - `S75/RieszConj.lean`: `conjArchWeight`, `rieszArchConj`, `archRieszMain`;
    - `S75/RieszWeilDirichlet.lean`: `rieszWeight_neg_conj`, `zeroSide_eq_of_riesz_conj`, `dirichlet_rieszWeil`;
    - `S75/ArchByPartsDirichlet.lean`: `integral_Ioi_mul_weilLap_pair`, `hasSum_rieszArchConj_archRieszMain`;
    - `S75/DirichletOrigin.lean`: `logDerivFinitePart_LFunction_zero_eq`, `logDeriv_dirichletXi_zero`;
    - `S75/ArchCompareDirichlet.lean`: `dirichletArchKernel`, `dirichletArchSide_eq`,
      **`dirichletExplicitFormula : DirichletExplicitFormula χ`**, `dirichlet_weil_positivity_paperLib` (GRH for `χ` a
      hypothesis).
  - For `L(s, χ)`, `χ ≠ 1` a character of the ideal class group of a number field (account §7.9):
    - `S75/HeckeClassXi.lean`: `heckeClassXi`, `heckeClassXi_one_sub` (root number `χ([𝔡])`),
      `heckeClassXi_inv_conj`;
    - `S75/HeckeClassZeros.lean`: `heckeClassXi_orderLE_one`, `re_mem_Ioo_of_heckeClassXi_eq_zero`,
      `heckeLFunctionC_one_ne_zero_of_sq_eq_one` (Landau), `untop₀_meromorphicOrderAt_heckeLFunctionC_zero`;
    - `S75/HeckeClassRiesz.lean`: `rieszRemainder_eq_heckeRieszZeroSide_of`;
    - `S75/ArchByPartsHecke.lean`: `hasSum_rieszArchConj_heckeRieszMain`;
    - `S75/ArchCompareHecke.lean`: `finitePart_eq_of_logDeriv_zero_eq_neg_conj`,
      `dedekindArchSide_eq_neg_rieszArchConj_heckeRieszMain`;
    - `S75/HeckeClassExplicit.lean`: `hecke_rieszWeil`, **`heckeClassExplicitFormula : HeckeClassExplicitFormula χ`**,
      `hecke_weil_positivity_paperLib` (GRH for `χ` a hypothesis).
- **Statement.** For a test function `u`, with `v(t) = u(t) + u(−t)`:
  `û(0) + û(1) + (1/2π)∫ û(1/2 + ir) K(r) dr = −∫ e^{−|x|/2} E(e^{|x|}) (L u)(x) dx`,
  `K(r) = −log π + Re ψ(1/4 + ir/2)`. Both sides are Laplace integrals of `v` on `t > 0`, at the rates `2n + 1/2`:
  - PaperLib's side by Gauss's series of `ψ` and Fourier inversion;
  - ours by parts against `L`.

  In `E`, the gamma correction's terms `e^{−(2k+1/2)t}` are eigenfunctions of `L` with eigenvalue `2k(2k + 1)`, and
  that is their Riesz denominator. So the trivial zeros `s = −2k` enter `E` exactly as the nontrivial ones enter the
  zero weight, with weight `1/(s(1 − s))`. The terms `e^{±t/2}` (eigenvalue `0`) and `t e^{t/2}` give
  `û(0) + û(1)`, the poles.
- **Classical link.** Gauss (1812) for the series of `ψ`; Weil (1952) for the archimedean distribution; Barner (1981)
  and Bombieri (2000) for the archimedean term as a sum over the trivial zeros. Our link reaches the standard term from
  a Sturm–Liouville computation on the half-line; no PaperLib theorem is used.
- **For `ζ_K`.** Each place settles its own account:
  - a real place by `ζ`'s series and `−log 2`;
  - a complex place (`Γ(s)`, trivial zeros at every `−k`) by the telescoping `Σ(1/(n+2) − 1/(n+1)) = −1`.

  The zero of `ζ_K` at `0`, of order `r₁ + r₂ − 1`, is the Jordan block `t e^{−t/2}` of `L` at eigenvalue `0`. It
  absorbs the left-over `∫_0^∞ e^{−t/2} v` that each place's index shift leaves behind. The discriminant enters only
  through the finite part of `ζ_K'/ζ_K` at `0`, which by `ξ_K(1 − s) = ξ_K(s)` is `n(γ + log 2π) − log |d_K| − γ_K`.
- **For `L(s, χ)`: the conj-even weight.** For a complex `χ` the zeros are symmetric under `ρ ↦ 1 − ρ̄` (the functional
  equation, then conjugation), so the zero weight is conj-even, `W(−x) = conj W(x)`, and the prime side pairs `χΛ`
  with `conj(χΛ)`, PaperLib's `b = conj a`. On the half-line the odd part of the weight leaves one boundary term,
  `(c − c̄ − κ + κ̄) u′(0)`, with `κ = L′/L(1, χ)` and `c` the finite part of `L′/L` at `0`. It vanishes because
  `c = −κ̄ + γ − log(N/2π)` (Davenport's `b(χ)`, both parities), that is `Im c = Im κ`. The parity of `χ` decides the
  bookkeeping: an odd `χ` needs no index shift (rates `2n + 3/2` on both sides, constant from the alternating harmonic
  series), an even `χ` shifts like `ζ` and its simple zero at `0` absorbs the left-over integral.
- **For a class group character: the poles become zeros.** `ξ_χ` has `ζ_K`'s gamma factor, so PaperLib's archimedean
  term is `ζ_K`'s. In the Riesz main term the pole `−y` of `ζ_K` disappears. The zero at `0` grows from order
  `r₁ + r₂ − 1` to `r₁ + r₂`, because every gamma pole at `0` now meets a zero of `L`. In the match, the index shift
  leaves `(r₁ + r₂)∫_0^∞ e^{−t/2} v`:
  - for `ζ_K`, one copy of it was the polar term `û(0)`;
  - for `χ`, the extra zero absorbs it.

  The constant is `c = −κ̄ + n(γ + log 2π) − log |d_K|`, from `ξ_χ′/ξ_χ(0) = −conj ξ_χ′/ξ_χ(1)`. It depends on
  `K` only through `n` and `d_K`, since a real and a complex place contribute the same `−(γ + log 2π)` per degree.
- **Could parallel.**
  - *Any real-shift gamma factor*: `hasSum_gammaArchSide` is PaperLib's archimedean term for one factor
    `Γ(λs + μ)` as Laplace integrals at the rates `(n + μ)/λ + 1/2`. These are the distances from the line to the
    trivial zeros `−(n + μ)/λ`. Dirichlet `L`-functions (`λ = 1/2`, `μ = 0` or `1/2`) and class group characters
    are done (above). Ramified Hecke characters fit the same template, with `Γ_ℝ(s + 1)` at the ramified real
    places; done in 1.92, with their functional equation built ourselves (account §7.10).
  - *The parity*: the archimedean term splits as the `H⁰ + H²` poles (eigenvalue `0`) plus a tower of
    trivial-zero eigenfunctions. Weil's functional is then a sum over all of `L`'s spectrum met by `ξ`: zeros, poles
    and trivial zeros.

### 1.82 Chowla–Selberg at Bolza's point: one Gamma period for `Ω` (6 Dec 2026)

- **Status.** Lean, standard axioms. `S73/BolzaThetaNull.lean`, `S73/ThetaAGM.lean`,
  `S73/SingularK.lean` (S73-PLAN §8.26): `θv_zero_eq_Θ`, `Θ_half_zero_ω_sq`, `agm_theta_sq`,
  `Θ_ω_sq_eq_legendreK`, `two_mul_legendreK_k₂`, `legendreK_k₂`, `θv_zero_chowla_selberg`,
  `thetaChi10_eq`, `thetaChi10_chowla_selberg`.
- **Statement.**
  - `agm(θ₃(iy)², θ₄(iy)²) = 1` for `y > 0`; at `y = √2`, `θ₃(√−2)² = 2K(√2 − 1)/π`.
  - `K(√2 − 1) = Γ(1/8)Γ(3/8)/(16 sin(π/8)√π)`, by one substitution and two beta integrals.
  - `θ[00; 00](Ω) = e^{πi/8}((√2 − i)/2)^{1/2} Γ(1/8)Γ(3/8)/(2π)^{3/2}`, and
    `χ₁₀(Ω) = i 2⁻¹⁶ θ₀₀(Ω)²⁰ = −2⁻¹⁶((√2 − i)/2)¹⁰(Γ(1/8)Γ(3/8))²⁰/(2π)³⁰`.
- **Classical link.** Jacobi's `θ₃² = 2K/π` with Gauss's AGM; the singular modulus `√2 − 1`; the
  singular value `K(k₂)` and the Chowla–Selberg formula for `ℚ(√−2)` (1967) `[memory]`. Our links
  reach them from the split at `diag(τ, τ)` (Landen) and at `Ω` (the reduction to genus one), with
  the substitution `σ` in place of the theory of complex multiplication.
- **Could parallel.**
  - *Class-mean Chowla–Selberg* (TauCeti's `chowlaSelberg_classMean`): with Lerch's formula and
    `2η³ = θ₂θ₃θ₄`, its case `D = 8` and this value are the same number.
  - *Other CM points*: each singular modulus with a beta substitution gives its `K`; in genus two,
    `θ` at a CM point with a split reduces the same way (§8.20's `m`).
  - *The split again*: `σ` changes sign under the automorphism `u ↦ (1 − u)/(1 + u)` of Bolza's
    curve, and the genus-two period reduces to `E_{√−2}` along it `[hand]`, as the theta values
    did along the split of §8.22.

### 1.83 `η(√−2)` both ways: theta, the class mean, and Lerch at `D = 8` (6 Dec 2026)

- **Status.** Lean, standard axioms. `S73/EtaSqrtTwo.lean`, `S73/EtaSqrtTwoClassMean.lean`
  (S73-PLAN §8.27): `jacobiTheta_two_mul_add_one_mul_eta`, `eta_neg_inv_sq`,
  `Θ_zero_half_ω_eq_eta`, `eta_ω_pow_four`, `eta_ω_eq`, `θv_zero_eq_eta_sq`;
  `discr_eq_neg_eight`, `classNumber_eq_one`, `image_one_eq_span`, `classMean_eight`,
  `logPeriod_ω`, `logDeriv_LFunction_one`, `gamma_eighths_prod`, `χK_values`,
  `logDeriv_LFunction_one_lerch_sum`.
- **Statement.**
  - `θ₄(2τ)η(2τ) = η(τ)²` on `ℍ`; at `√−2`, `θ₄(√−2) = √2 η(√−2)`.
  - `η(√−2) = (Γ(1/8)Γ(3/8))^{1/2}/(2^{11/8}π^{3/4})`, and
    `θ[00; 00](Ω) = 2^{5/4} e^{πi/8}((√2 − i)/2)^{1/2} η(√−2)²` at Bolza's point.
  - For `ℚ(√−2)`: `d_K = −8`, `h_K = 1`, `σ(𝓞_K) = ℤ + ℤ√−2`; Tau Ceti's class-mean
    Chowla–Selberg formula with this value gives
    `L′(1, χ₋₈)/L(1, χ₋₈) = γ + log(4√2π³) − 2 log(Γ(1/8)Γ(3/8))`
    `= γ + log 2π − ∑ χ₋₈(a) log Γ(a/8)`.
- **Classical link.** Jacobi's `θ₄ = η(τ/2)²/η(τ)`; the Chowla–Selberg value of `η` at
  discriminant `−8`; Lerch's formula (1897) at `D = 8` `[memory]`. Our link reaches Lerch's
  formula from the theta side (Landen, AGM, beta integrals) through Tau Ceti's class mean, with no
  Hurwitz zeta derivative. Lerch's formula itself is proved in PaperLib
  (`HurwitzZeta.deriv_hurwitzZeta_eq_log_Gamma`), not in Mathlib or Tau Ceti.
- **Could parallel.**
  - *Way 2 alone*: PaperLib's Lerch, `L(s, χ) = D^{−s}∑χ(a)ζ(s, a/D)` and the functional equation
    give `|η(τ_D)|` for every class-number-one `D` from the class mean alone.
  - *Genus two through genus one*: every number at Bolza's `Ω` is an algebraic multiple of a power
    of `η(√−2)²`; at other CM points with a split (§8.20's `m`) the same reduction should put
    `θ(Ω)` on `η` at the factors' CM points.

### 1.84 Braidings are quadratic forms: the parity, the semion, odd order, `A₂` (6 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/` (S76; account `docs/S76-BRAIDINGS.md`):
  `rSymbolsEquivBichar`, `QuadForm.ofBichar_halfPolar`, `QuadForm.halfPolar_ofBichar`,
  `exists_quadForm_eq`, `gaugeEquiv_iff`, `diagHom_sq`, `superVec`, `diagHom_parity`,
  `R_ne_of_sq_eq_neg_one`, `ofCocycle`, `ofAbelianCocycle`,
  `AbelianCocycle.monodromy_mul_right`, `AbelianCocycle.sq_self`,
  `AbelianCocycle.self_ne_of_coboundary`, `twoBraiding`, `semion`, `semion_not_coboundary`,
  `existsUnique_braiding_of_quadraticMap`, `a2QuadForm_gen`, `a2_braiding`.
- **Statement.**
  - Over TauCeti's trivial associator for a group `A`, R-symbols are exactly bicharacters
    `β(a, b) = R^{ab}`: each hexagon is linearity in one variable.
  - The self-braiding `q(a) = R^{aa}` is a quadratic form whose polar is the double braiding.
  - For `|A| = 2m + 1`, every `q` is realised (by `polar^{m+1}`), and `q` classifies braidings up
    to gauge.
  - For any abelian 3-cocycle `(ω, c)`:
    - the double braiding is a bicharacter;
    - `g² = 1 ⇒ c(g, g)² = ω(g, g, g)`.
  - On `ℤ/2` the four braidings `ζ ∈ μ₄` are `Vec`, super vector spaces (the parity), and the
    semion and anti-semion. The semion has `F = −1`, `R = i`, and its associator is not a
    normalised coboundary.
  - Discriminant forms of odd order are braidings through `e(x) = exp(2πix)`. For `A₂`, the twist
    is `e(1/3)` on `ℤ/3`.
- **Classical link.** Our links reached:
  - Joyal–Street's classification of braided pointed categories by `(A, q)` (1993), at odd order
    over the trivial associator, together with Eilenberg–MacLane's `H³_ab ≅ Quad` `[memory]`;
  - the semion obstruction `θ_g² = ω(g, g, g)` (Moore–Seiberg; Kitaev 2006 `[memory]`);
  - super vector spaces as the pointed shadow of Deligne's `Rep(G, z)`;
  - the `A₂` discriminant form of Nikulin's theory, through TauCeti's root-lattice isometry.

  The routes are our own: the half-polar bicharacter, and reading the hexagons on TauCeti's
  scalars.
- **Could parallel.**
  - *Milgram as a central charge.* Done the same day: 1.85.
  - *The Weil representation.* The double braiding and `q` should be the `S` and `T` of S73 (H3),
    and the genus-`g` theta transformation through `ℂ[A]^{⊗g}`.
  - *Parity.* S49's `(−1)^F` on the half-spin modules is `diagHom_parity`. The symmetric half of
    `μ₄` is where the corpus's commutative algebras live, and the semion is the first category
    beyond it.

### 1.85 The central charge of a braiding is Milgram's signature; the semion is `A₁` (6 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/Milgram.lean` (S76, account
  `docs/S76-BRAIDINGS.md` §1a): `gaussSum`, `gaussSum_eq_of_gaugeEquiv`, `gaussSum_eq_gaussSum`,
  `gaussSum_eq_signature`, `typeA_gaussSign`, `a2_gaussSum`, `AbelianCocycle.gaussSum`,
  `semion_self`, `semion_gaussSum`, `semion_gaussSum_eq`, `semion_gaussSum_eq_signature`,
  `one_add_I_eq_sqrt_two_mul_expCircle`.
- **Statement.**
  - The Gauss sum `∑_a R^{aa}` of a braiding depends only on its quadratic form, so it is a gauge
    invariant.
  - If the self-braiding is `e(q_L)` for the discriminant form of an even nondegenerate lattice
    `L`, the Gauss sum is `√|A_L| · e((t₊ − t₋)/8)`. The phase of the braiding is the signature
    modulo 8.
  - `Aₙ` has Gauss-sum invariant `n`. The `A₂` braiding has Gauss sum `i√3` (`c = 2`).
  - The semion's self-braiding is `e(q)` for the `A₁` discriminant form (`ℤ/2`, `q(1) = 1/4`).
    Its Gauss sum is `1 + i = √2 · e(1/8)` (`c = 1`). The `A₁` form needs the nontrivial
    associator (1.84).
- **Classical link.** Our links reached:
  - Milgram's formula, in TauCeti, read as a statement about braidings: the "Gauss sum = central
    charge" relation `∑ θ_a d_a² = D · e(c/8)` of modular tensor categories (Kitaev 2006,
    App. E; Bakalov–Kirillov §3.1 `[memory]`), in the pointed case `d_a = 1`;
  - level-one `SU(2)` (`A₁`, the semion) at `c = 1` and level-one `SU(3)` (`A₂`) at `c = 2`;
  - `1 + i = √2 e^{πi/4}`, as the agreement of the semion's two evaluations. *Corrected
    6 Dec 2026:* this first said "rather than from trigonometry". TauCeti's Milgram rests on the
    same identity, proved from `cos(π/4)`, in its rank-one base case (1.87), so it is a
    consistency check, not a second proof.

  The route is our own: TauCeti's Milgram, composed with the bicharacter dictionary of 1.84 and
  TauCeti's root-lattice isometry.
- **Could parallel.**
  - *Shimura's multiplier.* Done the same day: 1.87.
  - *Weil representation.* With the `S`-matrix (the double braiding, normalised), the `T`-matrix
    `q` and `(ST)³ = e(c/8) S²` `[memory]`, the Gauss sum is the phase that makes the
    representation of `SL₂(ℤ)` projective. This is S73 (H3).
  - *`E₈` and `c = 8`.* `E₈` has trivial category and signature 8: the Gauss sum `1` does not see
    `c` modulo 8 beyond 0. Central charge modulo 8 is all a braiding can carry.

### 1.86 `η(√−2)` the second way: Lerch at `s = 0`, the functional equation, the class mean (6 Dec 2026)

- **Status.** Lean, standard axioms. `Zeros/LerchStirling.lean` (our proof of Lerch's formula, 1.143;
  it replaced a PaperLib copy on 8 Dec 2026), `S73/EtaSqrtTwoLerch.lean` (S73-PLAN §8.28):
  `LerchStirling.deriv_hurwitzZeta_zero`,
  `logDeriv_LFunction_one_add_zero`, `LFunction_eq_hz`, `LFunction_zero`,
  `hasDerivAt_LFunction_zero`, `logDeriv_LFunction_one_eq`, `logPeriod_ω_eq`,
  `norm_eta_ω_pow_four`, `eta_I_mul`, `eta_ω_eq_classMean`.
- **Statement.**
  - For a primitive odd character `χ` mod `N` with `χ⁻¹ = χ` and `L(0, χ) ≠ 0`,
    `L′/L(1, χ) + L′/L(0, χ) = γ + log(2π/N)`; the root number drops out.
  - `L(s, χ₋₈) = 8^{−s}(ζ(s, 1/8) + ζ(s, 3/8) − ζ(s, 5/8) − ζ(s, 7/8))`, `L(0, χ₋₈) = 1`,
    `L′(0, χ₋₈) = −log 8 + ∑ χ₋₈(a) log Γ(a/8)`.
  - With Tau Ceti's class mean over its model of `ℚ(√−2)`:
    `η(√−2) = (Γ(1/8)Γ(3/8))^{1/2}/(2^{11/8}π^{3/4})`, with no step of the theta evaluation (1.83)
    in the dependency closure.
- **Classical link.** Lerch (1894/1897) and Chowla–Selberg (1949/1967) `[memory]`; the
  logarithmic form of the functional equation. Our link: 1.83 reached Lerch at `D = 8` from theta;
  here Lerch (PaperLib's proof) reaches the theta value, so the two are two proofs of one number.
- **Could parallel.**
  - *Every class-number-one `D`*: the functional-equation lemma is general; only the Hurwitz sum at
    level `D` is per-level.
  - *Any self-dual completed L-function*: `Λ(1 − s) = εN^{s−1/2}Λ(s)` gives
    `Λ′/Λ(1 − s) + Λ′/Λ(s) = −log N` whatever `ε` is, so the same step moves `ζ_K′/ζ_K` (Tau
    Ceti's Dedekind completion) between `0` and `1`.

### 1.87 Shimura's multiplier is the central charge of `⟨2N⟩`; every cyclic form is a braiding (6 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/{Cyclic, RankOne, RankOneSiegel}.lean`
  (S76, account `docs/S76-BRAIDINGS.md` §1b): `carry_assoc`, `carryCocycle`, `cyclicBraiding`,
  `cyclicBraiding_quadForm`, `rankOneModule_gaussSum_eq_signature`,
  `rankOneModule_gaussSum_eq_sum`, `rankOneModule_gaussSum_eq_sqrt_mul_semion`,
  `not_exists_braiding_rankOneModule`, `rankOneBraiding`, `rankOneBraiding_gaussSum`,
  `gauss4N_one_eq_gaussSum`, `gauss4N_one_eq_signature`, `gauss4N_one_of_milgram`,
  `rankOneBraiding_gaussSum_eq_gauss4N`.
- **Statement.**
  - On `ℤ/n`, `ω(a, b, c) = ε^{a · carry(b, c)}` is a normalised 3-cocycle for `ε^n = 1`. For
    `n` even and `ζ^{2n} = 1`, `c(a, b) = ζ^{ab}` is an abelian cocycle over it, with
    `ε = ζ^n`. Every quadratic form on `ℤ/n` (`n` even) is the self-braiding of one of these,
    at `ζ = q(1)`. With 1.84 (odd order), every quadratic form on a cyclic group is a braiding.
  - The rank-one lattice `⟨2N⟩` has discriminant form `ℤ/2N`, `q(μ) = μ²/4N`. No braiding over
    the trivial associator has this form, for any `N`: `(R^{gg})^{2N} = 1` against
    `e(1/4N)^{2N} = −1`. Its braiding lives over the carry cocycle with `ε = −1`.
  - The Gauss sum of `⟨2N⟩` and of its braiding is `∑_{μ mod 2N} e(μ²/4N) = √(2N) · e(1/8)`,
    which is `√N` times the semion's.
  - This sum is `gauss4N N 1` of the plus-space files. The eighth root of unity in Shimura's
    theta multiplier at `γ = (−1 0; 4N −1)` is the central charge `1` of `⟨2N⟩`.
- **Classical link.** Our links reached:
  - Eilenberg–MacLane's `H³_ab(ℤ/n, Kˣ) → Quad(ℤ/n)` is onto, with the standard carry
    representatives (Eilenberg–Mac Lane 1950s; Joyal–Street 1993 `[memory]`);
  - the braided category of the lattice vertex algebra `V_{⟨2N⟩}` (level-`2N` `U(1)`, spins
    `μ²/4N`), whose associator is the carry sign `[memory]`;
  - Gauss's evaluation `∑_{μ mod 2N} e(μ²/4N) = (1 + i)√N`, which TauCeti already proves by
    Landsberg–Schaar (`TauCeti.sum_range_two_mul_cexp_two_pi_I_sq_div_four_mul`, at our pin
    since 2 Dec 2026) as the base case of its Milgram. Our `gauss4N_one` (5 Dec 2026) re-proved
    it from Shimura's multiplier without citing TauCeti. Its docstring now credits TauCeti, and
    `gauss4N_one_eq_gaussSum` joins the two.

  The routes are our own: the carry cocycle on TauCeti's symbols, the bilinearity obstruction,
  and the identification of the plus-space sum with a discriminant Gauss sum.
- **Could parallel.**
  - *Other theta multipliers.* Each `e(c/8)` in a theta transformation law should be the central
    charge of the lattice's discriminant braiding. The genus-`g` theta multiplier gives the Weil
    representation on `ℂ[A]^{⊗g}` (S73 H3).
  - *Products.* Non-cyclic groups of even order (`ℤ/2 × ℤ/2` with its four forms, `D₄`'s
    discriminant) need a cocycle mixing the factors. This is the rest of open item 1.
  - *The parity.* In the cyclic family at `n = 2`, `ζ = q(1)`. Super vector spaces are `ζ = −1`,
    so `ε = ζ² = 1` and the associator is trivial. The semion is `ζ = i`, so `ε = −1`. The sign
    `ε = ζ^n` carries the whole obstruction of 1.84 (`sq_self`).

### 1.88 `L(0, χ_K) = 2h/w` from the Epstein value `−1`; Chowla–Selberg in Gamma form; the nine `h = 1` fields (6 Dec 2026)

- **Status.** Lean, standard axioms. `S73/ChowlaSelbergGamma.lean`,
  `S73/ChowlaSelbergHeegner.lean` (S73-PLAN §8.29): `LFunction_zero_eq_sum`,
  `hasDerivAt_LFunction_zero`, `LFunction_χK_zero`, `classNumber_eq_sum`, `chowlaSelberg_gamma`,
  `eta_pow_four_of_classNumber_eq_one`, `eta_3` … `eta_163`, `eta_I`, `norm_eta_rho_pow_four`.
- **Statement.**
  - Lerch at every level: `L(0, χ) = −(1/N) Σ χ(j) j`,
    `L′(0, χ) = −log N · L(0, χ) + Σ χ(j) log Γ(j/N)` for `χ ≠ 1` mod `N`.
  - For every imaginary quadratic field, `L(0, χ_K) = 2h/w`, so `h = −(w/2D) Σ χ_K(a) a`: each
    ideal class contributes S41's Epstein value `Z_J(0) = −1`, divided by `w` (S42's class sum).
  - `(1/h) Σ_C log(4π Im τ_C |η(τ_C)|⁴) = −½ log D + (w/2h) Σ_{0<a<D} (d_K/a) log Γ(a/D)`.
  - At `D = 3, 4, 7, 8, 11, 19, 43, 67, 163`:
    `4π Im τ_D |η(τ_D)|⁴ = D^{−1/2} (Π Γ(a/D)^{(−D/a)})^{w/2}`; `η(i) = Γ(1/4)/(2π^{3/4})`.
- **Classical link.** Dirichlet's class number formula at `s = 0` (1839) and the Chowla–Selberg
  formula (1949/1967) `[memory]`. Our link: the Epstein side (S41, S42) gives `L(0) = 2h/w`
  directly, so the Gamma formula needs no Gauss sum, no root number and no per-field `L(0)`.
- **Could parallel.**
  - *Each class separately*: S42's `classL` gives `L(s, ψ)` for characters `ψ` of the class
    group by the same Epstein sums; at `s = 0` and with the derivative, the class mean would split
    into Kronecker limit formulas for each `ψ` (genus characters first).
  - *Siegel's genus two*: the same "value at `0` of a continued Epstein function" for S62's
    `siegelEpstein` would give the analogue of `2h/w` for lattices of rank four.

### 1.89 The modular data of a braiding is the Weil representation; its anomaly is the Gauss sum (6 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/{Twist, Weil, RankOneJacobi}.lean` (S76,
  account `docs/S76-BRAIDINGS.md` §1c), on our own Weil operators `Braiding/WeilOwn.lean` (S77, 7 Dec
  2026; until then a copy of PaperLib's `WeilOperator.lean`, now deleted): `AbelianCocycle.self_mul`,
  `AbelianCocycle.quadForm`, `modularS`, `modularT`, `toLinAlgEquiv'_modularS`,
  `toLinAlgEquiv'_modularT`, `modularS_mul_modularT_pow_three`, `braiding_modular`,
  `braiding_modularS_mul_modularT_pow_three`, `semion_modular`, `rankOneBraiding_modular`,
  `zFourier_eq_modularS`, `CompData.sLaw_iff_modularS`, `CompData.modularT_mulVec_comp_add_one`,
  `CompData.modularS_mulVec_comp_neg_inv`.
- **Statement.**
  - For any abelian 3-cocycle `(ω, c)` on a finite abelian group, the twist `θ(a) = c(a, a)` is a
    quadratic form whose polar is the monodromy `c(a, b) c(b, a)`. The associator terms cancel by
    one instance of the cocycle identity.
  - The modular data `T = diag θ`, `S = |A|^{−1/2} (c(a, b) c(b, a))⁻¹` of a twist `θ = e(Q)` are
    the Weil operators of `(A, Q)`. For `Q` nondegenerate, `S² = C` and
    `(ST)³ = (Σ_a θ_a / √|A|) · C`: the anomaly is the phase of the Gauss sum, `e(c/8)` with `c`
    the central charge (1.85).
  - The semion (nontrivial associator, `A₁`) and the `⟨2N⟩` braiding (carry associator) have
    `(ST)³ = e(1/8) · C`. A braiding with the discriminant form of an even lattice `L` has
    `(ST)³ = e((t₊ − t₋)/8) · C`.
  - The finite Fourier transform in the `S`-law of the theta components of a Jacobi form of index
    `N` is `√(2N) · S⁻¹` for the `⟨2N⟩` braiding, and `T F(τ + 1) = F(τ)`. The components
    transform by `S⁻¹ = S̄` and `T⁻¹ = T̄`, the dual Weil representation on the generators. 1.43
    noted that this representation was never built; it is now this one.
- **Classical link.** Our links reached:
  - Eilenberg–Mac Lane's trace map `H³_ab(A, Kˣ) → Quad(A, Kˣ)` `[memory]`;
  - the modular data of pointed modular categories as the Weil representation of the
    discriminant form, with `(ST)³ = (p₊/D) S²` (Bakalov–Kirillov §3.1; Kitaev 2006, App. E;
    Weil 1964; Nobs–Wolfart and Skoruppa for finite quadratic modules `[memory]`);
  - the Weil representation of `⟨2N⟩` on the theta components of Jacobi forms (Eichler–Zagier
    1985, §5 `[memory]`).

  The Weil operators and their relations are PaperLib's (proved, copied). Our routes are the trace
  map from the hexagons, the identification of a braiding's matrices with PaperLib's operators
  over nontrivial associators, and the plus-space `S`-law read as `S⁻¹`.
- **Could parallel.**
  - *Condensation.* PaperLib's `weilS_comp_isotropicInd` intertwines the Weil operators of `A` and
    of `H^⊥/H` for an isotropic `H`. In anyon language this is condensing the bosons `H`
    `[memory]`. It should give the braidings of `H^⊥/H` from those of `A`, as in gluing lattices.
  - *Symmetries.* `O(A)` acts on `ℂ[A]` and commutes with `S` and `T` (PaperLib's
    `orthogonalAction`): the braided autoequivalences of the pointed category.
  - *Lattice theta.* Done in 1.90. This bullet said that TauCeti had no bridge from
    `ZLattice.DiscriminantGroup` to `FiniteQuadraticModule` at our pin. That was wrong: TauCeti's
    rational model (`ZLattice.ratModelDiscriminantGroupEquiv`) is such a bridge. The theta vector
    carries `S` itself, not `S⁻¹`.
  - *Genus `g`.* `Sp(2g, ℤ)` on `ℂ[A]^{⊗g}` (S73 H3). PaperLib's `prodTensorEquiv` gives the
    tensor products.

### 1.90 The theta vector of an even lattice carries the Weil representation of its braiding (6 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/LatticeTheta.lean` (S76, account
  `docs/S76-BRAIDINGS.md` §1d): `latticeModule`, `latticeEquiv`, `discriminantQuadraticChar_eq`,
  `discriminantPairingChar_eq`, `thetaVec`, `thetaVec_zero`, `thetaVec_one_vadd`,
  `thetaVec_S_smul`, `thetaVec_modularT`, `thetaVec_modularS`, `latticeModule_modular`.
- **Statement.** Let `L` be an even full lattice in a Euclidean space of dimension `2k`, with
  discriminant form `(A_L, q_L)`.
  - TauCeti's rational model makes `A_L` a finite quadratic module (`latticeModule`). TauCeti's
    theta phases `e(q_L)`, `e(b_L)` are `e` of its quadratic map and pairing, by definition.
  - The theta vector `Θ_L = (θ_a)_{a ∈ A_L}` satisfies `Θ_L(τ + 1) = T Θ_L(τ)` and
    `Θ_L(−1/τ) = (−i)^k τ^k · S Θ_L(τ)`, with `S`, `T` the Weil operators of `A_L`, equivalently
    the modular data of any braiding whose twist is `e(q_L)`.
  - For such a braiding `S² = C` and `(ST)³ = i^k · C = e(2k/8) · C`: the anomaly is the rank.
  - `θ_0` is the theta series of `L`, so every lattice theta series in the corpus is a component
    of such a vector (S76 §1d lists the files).
- **Classical link.** Our link reached the theorem that the theta vector of an even lattice is a
  vector-valued modular form for the Weil representation `ρ_L` (Schoeneberg 1939; Borcherds 1998,
  Theorem 4.1 `[memory]`). In vertex algebra terms, the characters of `V_L` transform by the
  modular data of its braided category, with central charge `rank L` (Dong 1993; Dong–Lepowsky
  `[memory]`). The analytic laws and the analytic Milgram formula are TauCeti's. Our route
  identifies them with the matrices of a braiding and with PaperLib's operators, through
  TauCeti's rational model.
- **Could parallel.**
  - *Theta decomposition.* The theta vector carries `S`, `T`; the plus-space components of a
    Jacobi form carry `S⁻¹`, `T⁻¹` (1.89). Pairing them gives the invariance of
    `Σ_μ h_μ θ_μ`. For `⟨2N⟩` this needs rank one, so half-integral `k` and `Mp₂(ℤ)`.
  - *Gluing.* An even overlattice `M ⊃ L` is an isotropic subgroup `H = M/L` of `A_L`, and
    `Θ_M` is a sum of components of `Θ_L` over `H`. PaperLib's `weilS_comp_isotropicInd` should
    then read gluing as condensation of the bosons `H`.
  - *Genus `g`.* The same with `Sp(2g, ℤ)` on `ℂ[A_L]^{⊗g}` and the Siegel theta series of
    `Siegel/`.

### 1.91 Hayashida–Nishi at `m = 5, 6, 7, 15`: Hermitian forms over maximal orders, and Minkowski for the second cusp (6 Dec 2026)

- **Status.** Lean, standard axioms. `S73/HayashidaNishi.lean`, `S73/HayashidaNishiFifteen.lean`
  (S73-PLAN §8.30): `pfPair_L₆_curveClassD_ne_two`, `pfPair_L₅_curveClassD_ne_two`,
  `not_act_realifyD_L₅`, `act_omegaQ_iff`, `pfPair_nsClassQ_curveClassQ`,
  `exists_isUnit_herm_eq_one`, `principal_polarisation_seven`, `exists_deg_le_three`,
  `degree_one_fifteen`, `principal_polarisation_fifteen`, `second_product_fifteen`.
- **Statement.**
  - For `E = ℂ/O` with `O` the maximal order of `ℚ(√−m)`, the elliptic curves on `E × E` with
    `O`-action are `E_𝔟`, given by vectors of `𝔟̄²` with `L · C = deg / N(𝔟)`.
  - `m = 5, 6`: `L₅ = [[2, −√−5], [√−5, 3]]` and `L₆ = [[2, 1 − √−6], [1 + √−6, 4]]` meet no
    elliptic curve once, so they are theta divisors of smooth genus-two curves.
  - `m = 7`: one class of unimodular Hermitian forms over `ℤ[(1 + √−7)/2]`; every principal
    polarisation of `E × E` is the product one.
  - `m = 15`: every principal polarisation meets a curve from `E` or `E_𝔞` once; `(4, 4, √−15)`
    is the product polarisation of `E_𝔞 × E_𝔞 ≅ E × E` and needs the curves from `E_𝔞`.
  - Over any `ℤ[ω]`, `ω² = a + bω`: `NS(E × E) = Herm₂(ℤ[ω])` is the `−a` eigenspace of `ω ∧ ω`.
- **Classical link.** Hayashida–Nishi (1965), Weil's product-or-Jacobian theorem (1957),
  Minkowski's convex body theorem (1896), Bianchi's two cusps for `h = 2` `[memory]`. Our link:
  the cusps of `GL₂(O)` are the ideal classes, and the elliptic curves `E_𝔟` on `E × E` are
  exactly what a reduction at the second cusp sees; Minkowski finds a short vector of all of `O²`
  and its content `(p, q)` names the cusp.
- **Could parallel.**
  - *Class counts*: the same two-cusp reduction would count the genus-two curves with Jacobian
    `E × E` for `m = 5, 6` (Hayashida–Nishi's class numbers), and `Aut(A, L)` as in §8.21.
  - *Higher class number*: for `h ≥ 3`, one cusp per class and one residue-field test per prime
    of small norm; the Minkowski bound grows with `|D|`, the content argument does not change.
  - *Physics*: the two cusps as two boundary components of the moduli (two "vacua") of a
    compactification on `E × E`; recorded only as a parallel.

### 1.92 Ramified Hecke characters by Hecke's route: one root number for every class, and unshifted odd towers (6 Dec 2026)

- **Status.** Lean, standard axioms. Nine files in `S75/` (account `docs/ZETA-TATE-CONSOLIDATION.md` §7.10, sheet
  `docs/S75-RAMIFIED-HECKE.md`):
  - `HeckeThetaInversion.lean`: `heckeTheta_inv`, `exists_mem_dual_spanSingleton_mul_add_eq_one`;
  - `HeckeUnfolding.lean`: `heckeConeEquiv`, `heckeCone_integral_eq`, `HeckeCone.mellinConst_eq`;
  - `HeckeRayClassSum.lean`: `heckeClassSumKernel_hasMellin`, `mellinConst_rayGrossencharacter`;
  - `HeckeKernelFE.lean`: `heckeMellinKernel_inv`, `heckeKernelFEPair`, `norm_heckeKernelRoot`;
  - `HeckeRayXi.lean`: `rayXi`, `rayRootNumber_eq`, `rayXi_one_sub`, `heckeLFunctionC_eq_rayXi_mul`,
    `isRayCompletion_rayXi`, `heckeXiRoot_eq_rayRootNumber`, **`exists_rayClassExplicitFormula`**,
    `rayClass_weil_positivity` (GRH for `ψ` a hypothesis);
  - `RayExplicit.lean`: `IsRayCompletion`, `IsRayCompletion.explicitFormula`, `IsRayCompletion.weil_positivity`;
  - `ArchRay.lean`: `rayArchSide_eq_neg_rieszArchConj_rayRieszMain`; `RayRiesz.lean`:
    `rieszRemainder_eq_rayRieszZeroSide_of`; `RayNonvanishing.lean`: `heckeLFunctionC_ne_zero_of_one_le_re_of_entire`.
- **Statement.** Let `ψ ≠ 1` be a primitive ray class character of a number field `K`, with conductor `𝔣 · ∞_S`.
  - `L(s, ψ)` is entire, and nonzero on `Re s ≥ 1`.
  - `F(s) = (|d_K| N𝔣)^{s/2} Γ_ℝ(s)^{r₁ − |S|} Γ_ℝ(s + 1)^{|S|} Γ_ℂ(s)^{r₂} L(s, ψ)` is entire of order one, and
    `F(1 − s) = W(ψ) conj F(s̄)`.
  - `W(ψ) = (−i)^{|S|} τ(χ, y₀) conj N(y₀^p)/(√N𝔣 |N(y₀^p)|) · ψ(y₀𝔣𝔡)` for any `y₀ ∈ 𝔣^∨` with `y₀𝔣𝔡 + 𝔣 = 1`;
    `|W(ψ)| = 1`, and `W(ψ)` does not depend on `y₀`.
  - Weil's explicit formula holds in PaperLib's shape.
- **Three structures.**
  - *One root number for every class.* `F` is a sum over the ideal classes of theta Mellin transforms. Inversion
    sends the representative `𝔞_c` to `J_c = (y₀𝔣𝔡𝔞_c)⁻¹`. The product `J_c 𝔞_c = (y₀𝔣𝔡)⁻¹` is the same for every
    class, so the class factors collapse to the single value `ψ(y₀𝔣𝔡)`. Inversion permutes the classes,
    `c ↦ [y₀𝔣𝔡]⁻¹ c⁻¹`, with a constant twist. At conductor one, with `y₀ = 1`, the twist is §7.9's `χ([𝔡])`.
  - *The ramified real places are odd towers.* `Γ_ℝ(s + 1)` has trivial zeros at `−1, −3, …` and no pole at `0`. In
    the Riesz bookkeeping (1.81) they are the eigenfunctions `e^{−(2k + 3/2)t}` of `L`, with no index shift, as for an
    odd Dirichlet character. The zero of `L(·, ψ)` at `0` drops to order `r₁ − |S| + r₂`. The finite part sees only
    the degree `n`.
  - *One interface.* `IsRayCompletion` separates the analytic chain (theta → kernel pair → class sum) from the
    explicit-formula chain (Riesz identity → archimedean match). It has seven fields, and each conductor has a witness:
    `heckeClassXi` at conductor one, `rayXi` otherwise. A completion with given gamma factor is unique
    (`IsRayCompletion.unique`).
- **Classical link.** Hecke (1918, 1920); Tate (1950); Neukirch, ch. VII §8; Landau (1905); Weil (1952) `[memory]`.
  Our links reach Hecke's functional equation, with its Gauss-sum root number of modulus one, and the standard
  archimedean term for ramified characters. The route is TauCeti's theta series and Gauss sums plus our own S75 Riesz
  framework; PaperLib was not used.
- **Could parallel.**
  - *Non-zero infinity type.* H1–H4 already hold for any Grössencharacter (`Tr p ≠ 0` gives `ε = 0`). Only the
    archimedean match is restricted to the three towers `Γ_ℝ(s)`, `Γ_ℝ(s + 1)`, `Γ_ℂ(s)`. Adding `Γ_ℂ(s + k/2)` would
    make the Hecke `L`-functions of CM elliptic curves, such as `L(E_i, s)` (S42, S62), instances.
  - *Quadratic `ψ`.* Classically `W(ψ) = 1`, since `L(s, ψ) = ζ_L(s)/ζ_K(s)` for the quadratic extension `L/K` cut
    out by `ψ`. Not formalised; at `K = ℚ` it is Gauss's sign of the quadratic Gauss sum.
- **Calibration at `K = ℚ`** (`S75/RayRootRat.lean`). `W(ψ)` equals Mathlib's Dirichlet `rootNumber χ =
  τ(χ)/(i^a √N)` for every primitive `χ ≠ 1` (`rayRootNumber_toPrimitiveRayClassCharacter`), and every ray
  completion of `ψ` is `N^{s/2}` times Mathlib's `completedLFunction χ`. Mathlib's construction goes through Hurwitz
  zeta functions and the finite Fourier transform; ours through Hecke's theta inversion with the parameter `y₀`. The
  two normalisations of the Gauss sum agree.
  - *Artin `L`-functions.* By Brauer induction, an Artin `L`-function is a quotient of products of these. The
    explicit formula is additive in `L′/L`, so it would follow for every Artin `L`-function, with zeros and poles
    counted with sign, without the Artin conjecture (as in Weil 1952).

### 1.93 Moment blow-up is an abscissa crossing; the fixed point has complex dimensions `1/3 + πiℤ/log λ` (6 Dec 2026)

- **Status.** Lean, standard axioms. `S73/ShellAbscissa.lean` (S73-PLAN §9.1): `LSeries_shellCoeff`,
  `LSeries_shellCoeff_zero`, `moment_lt_top_iff`, `moment_eq_top_of_lt_abscissa`,
  `moment_lt_top_of_abscissa_lt`, `countable_blowupTime_ne`, `flux_fixedPoint`, `field_fixedPoint`,
  `abscissa_fixedPoint`, `LSeries_fixedPoint`, `cpow_eq_one_iff_poles`.
- **Statement.**
  - Shell energies `e_j ≥ 0` at wavenumbers `λ^j`, placed at `n = λ^j`, form a Dirichlet series whose
    value at `w = −2s` is the moment `M_s = ∑ λ^{2sj} e_j`; the value at `s = 0` is the energy.
  - With `σ = −(abscissa)/2`, moments above `σ` are infinite and moments below are finite; for a flow
    `e(t)` the first time `M_s = ∞` equals the first time `σ(t) < s` for all but countably many `s`.
  - The constant-flux fixed point `a_j = cλ^{−j/3}` of the dyadic model has `σ = 1/3` and
    `M(s) = c²/(1 − λ^{2s − 2/3})`, with poles exactly at `s ∈ 1/3 + (πi/log λ)ℤ`.
- **Classical link.** Abscissae of Dirichlet series (Landau, Hardy–Riesz); Froda's theorem; the dyadic
  model and its fixed point (Desnyansky–Novikov 1974, Katz–Pavlović 2005, Cheskidov–Friedlander–Pavlović
  2007); complex dimensions of fractal strings (Lapidus–van Frankenhuijsen); log-periodicity in
  discrete scale invariance (Sornette 1998). Our link: the regularity index of a shell flow is an
  abscissa, and self-similar shell profiles have complex dimensions.
- **Could parallel.**
  - *(iii) of S73 §5*: a backward discretely self-similar blow-up profile `a_j(t)` should give a
    time-dependent abscissa reaching `s` at the blow-up time, with poles on a moving vertical line.
  - *`D_log`*: `−d/dw` on the shell series is multiplication by `j log λ`, the derivation of
    `CauchyDirichlet/LogDerivation`; the flux telescoping of `DyadicShell` is a candidate Leibniz rule
    (S73 §5 (ii), F2).
  - *Physics*: `σ(t)` as a running "spectral dimension" of the cascade; recorded only as a parallel.

### 1.94 Gluing a lattice is condensing its braiding (6 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/{Condensation, Gluing}.lean` (S76, account
  `docs/S76-BRAIDINGS.md` §1e): `isotropicRes_comp_weilT`, `isotropicRes_comp_weilS`,
  `modularS_mulVec_isotropicRes`, `condensed_modularS_mul_modularT_pow_three`, `glueSubgroup`,
  `isIsotropic_glueSubgroup`, `thetaCoset_eq_sum_glueSubgroup`, `thetaSeries_eq_sum_glueSubgroup`,
  `isotropicRes_thetaVec_mk`, `isotropicRes_thetaVec_S_smul`, `isotropicRes_thetaVec_one_vadd`.
- **Statement.**
  - For an isotropic subgroup `H` of a finite quadratic module `A`, summing over the fibres of
    `H^⊥ → H^⊥/H` intertwines the Weil operators: `R T_A = T_B R`, and `R S_A = S_B R` when `A` is
    nondegenerate, `B = H^⊥/H`. For braidings this is condensation of the bosons `H`. The
    anomaly `e(σ/8)` is unchanged.
  - For even lattices `L ≤ M`, `H = M/L` is isotropic in `A_L`, and the classes of `M^∨` lie in
    `H^⊥`. Then `θ_{x+M} = Σ_{h ∈ H} θ_{[x]+h}`, so `Θ_M = Σ_{h ∈ H} θ_h`, and the condensed theta
    vector `R Θ_L` transforms by the Weil operators of `H^⊥/H`.
- **Classical link.** Our links reached:
  - Nikulin's gluing (1979, §1.4), proved in TauCeti on the rational side;
  - the theta series of a glued lattice as a sum over the glue (Conway–Sloane ch. 4 `[memory]`);
  - the maps between the Weil representations of `A` and `H^⊥/H` on vector-valued modular forms
    (Bruinier; Scheithauer 2009 `[memory]`);
  - anyon condensation (Bais–Slingerland 2009; Kong 2014 `[memory]`).

  PaperLib defines the fibre sum (`isotropicRes`, in the copied file). The intertwining is our own
  proof, by character orthogonality on `H`.
- **Could parallel.**
  - *Examples.*
    - `E₈ = D₈⁺` and `D₁₆⁺`: `Θ = θ_0 + θ_s`, the spinor boson condensed from `Spin(2n)_1`.
    - The code lattices of `Hub/CodeTheta`: Construction A is gluing `√2 ℤⁿ` along a doubly even
      code, so the weight enumerator is the condensation map.
    - `K₁₂ ⊕ K₁₂ ⊂ Λ₂₄` (CS-FRAMES).
  - *Lagrangian `H`.* A unimodular overlattice is a Lagrangian `H`, with `H^⊥/H = 0`. Then `R Θ_L`
    is a scalar modular form, and the anomaly forces `8 | 2k`.
  - *Genus two.* Principal polarisations on `E × E` are unimodular Hermitian `O`-lattices of rank
    two (S73 §8.30, adopted by this session). Their classes are gluings of `O`-lattices.

### 1.95 The infinite dyadic model blows up by a Riccati inequality for a linear shell moment (6 Dec 2026)

- **Status.** Lean, standard axioms. `S73/DyadicBlowup.lean`, `S73/DyadicViscous.lean` (S73-PLAN
  §9.2): `tsum_field`, `cross_le`, `sq_tsum_le`, `sq_moment_le`, `riccati_ineq`, `hasDerivAt_moment`,
  `lifespan_le`, `energy_const`, `riccati_visc`, `lifespan_le_of_riccati_sub`, `lifespan_le_visc`,
  `weights_witness`.
- **Statement.**
  - For `a_j' = λ^{j−1}a_{j−1}² − λ^ja_ja_{j+1}` and `1 < q < λ`: `H = ∑ q^ja_j` satisfies
    `H' ≥ (q − 1)∑(qλ)^ja_j² ≥ (q − 1)(1 − q/λ)H²` along every solution with `|a_j| ≤ Kρ^j`,
    `qλρ² < 1`; hence such a solution with `H(0) > 0` lives at most `1/((q − 1)(1 − q/λ)H(0))`,
    while its energy is constant.
  - With dissipation `νκ^ja_j`, `qκ² < λ`, the same holds for large `H(0)` with lifespan
    `4/((q − 1)(1 − q/λ)H(0))`.
- **Classical link.** Katz–Pavlović (2005, including viscous `α < 1/4`), Kiselev–Zlatoš (2005, no
  positivity), Waleffe (2006), Cheskidov (2008, viscous `α < 1/3`), Jeong–Li (2014). Our link: with
  `q = λ^β` the Cauchy–Schwarz constant `(1 − λ^{β−1})⁻¹` is the Euler factor of the shell series at
  `1 − β`, and the proof runs on the shift `λ^{−w}` (energy moving one shell up).
- **Could parallel.**
  - *(iii) of S73 §5*: the time `T*` and the profile near it, against the abscissa path `σ(t)` of
    STRUCTURES 1.93: by Cauchy–Schwarz `H` is finite while some `M_s`, `s > β`, is, so an infinite
    `H` forces `σ(t) ≤ β`.
  - *Shift vs derivation*: in the Bell/Witt hub, the shift is the Frobenius-like operator and
    `D_log` the derivation; here only the shift is needed.
  - *Physics*: an energy-conserving cascade reaching infinite wavenumber in finite time (anomalous
    transfer); recorded only as a parallel.

### 1.96 Galerkin truncations on `T³` are energy-neutral: triad cancellation as an involution (6 Dec 2026)

- **Status.** Lean, standard axioms. `S73/GalerkinEnergy.lean` (S73-PLAN §9.3):
  `pair_nonlin_eq_zero`, `sum_tri_eq_zero`, `pair_leray_nonlin`, `hasDerivAt_energy`,
  `shear_isGalerkinField`.
- **Statement.**
  - For a real divergence-free finite Fourier sum `u` on `T³`, `⟨(u·∇)u, u⟩ = 0`, also after the
    Leray projection.
  - For the Galerkin system `û_k' = −P_kB_k − ν|k|²û_k` on any finite `S ⊆ ℤ³`,
    `E' = −2ν ∑_{k ∈ S} |k|²|û_k|²`.
- **Classical link.** Leray (1934); per-triad energy conservation (Kraichnan). Our link: the
  cancellation is the involution `q ↔ r` on triads `p + q + r = 0`, and the dyadic model's telescoping
  flux (STRUCTURES 1.95, `DyadicShell`) is its nearest-neighbour shadow.
- **Could parallel.**
  - *Helicity*: the same involution with `û_q · û_r` replaced by `û_q · (ik × û_r)`-type terms should
    give conservation of helicity `∑ û_k · (ik × conj û_k)` for the inviscid Galerkin flow (F4).
    Done in 1.104 (6 Dec 2026). One involution was not enough: it took `p ↔ q` and `p ↔ r`.
  - *Shell models*: the shell version is `sum_mul_field_eq_zero`; models with other triad
    interactions (Sabra, GOY) would be other involutions.

### 1.97 Worked gluings: `E₈` from `D₈` by the spinor, and a code as glue (6 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/WorkedGluing.lean` (S76, account
  `docs/S76-BRAIDINGS.md` §1f): `realModelSub`, `glueHom_eq_zero_iff`, `mem_glueSubgroup_dn`,
  `spinorGlue_ne_zero`, `thetaSeries_dnPlus`, `E₄_eq_d8`, `E₄_sq_eq_d16`, `codeGlue_injective`,
  `exists_codeGlue_eq`, `thetaSeries_codeLattice`, `E₄_eq_hamming8_glue`.
- **Statement.**
  - A sublattice `K` of a rational lattice `M` with `d • M ⊆ K` sits in the real model space of
    `M` as a full lattice, so 1.94 applies to TauCeti's rational overlattices.
  - For `8 ∣ n`, `n > 0`: the glue subgroup of `Dₙ ⊂ Dₙ⁺` is `{0, [s]}`, `s = (½, …, ½)`, so
    `Θ_{Dₙ⁺} = Θ_{Dₙ} + θ_{s + Dₙ}`. Hence `E₄ = Θ_{D₈} + θ_{s + D₈}` and
    `E₄² = Θ_{D₁₆} + θ_{s + D₁₆}`.
  - For an additive code `C ⊆ (ℤ/m)^ι` with `A(C)` even, the glue subgroup of `A(0) ⊂ A(C)` is
    the code, one class per codeword, so `Θ_{A(C)} = Σ_{c ∈ C} θ_{c̃ + A(0)}`. For the Hamming
    code, `E₄ = Σ_{c ∈ H₈} θ_{c̃ + 2ℤ⁸}`.
- **Classical link.** Our links reached `E₈ = D₈⁺` with `Θ = θ_0 + θ_s` (Conway–Sloane, *SPLAG*
  ch. 4 `[memory]`), Construction A as gluing along the code (Conway–Sloane ch. 7; Broué–Enguehard
  1972 `[memory]`), and in physics the extension `so(16)₁ ⊂ (e₈)₁` by the spinor boson
  `[memory]`. TauCeti proves the rational side (isotropic, Lagrangian spinor subgroup; the
  discriminant module `(ℤ/m)^ι` of `A(0)`).
- **Could parallel.**
  - The coset values `θ_{c̃ + 2ℤⁿ} = A^{n − wt c} B^{wt c}` from `Hub/CodeTheta`'s factorisation:
    then the condensation map `R` is the weight enumerator, and `R S = S_B R` (1.94) is a
    MacWilliams identity for doubly even codes.
  - The Schottky pair `E₈ ⊕ E₈`, `D₁₆⁺` (S44, S46): the spinor gluing at genus `g`.
  - `K₁₂ ⊕ K₁₂ ⊂ Λ₂₄` (CS-FRAMES).

### 1.98 Tate's multiplicity is the polar coefficient of Weil's explicit formula for `ζ_{ℚ(i)}(s − 1)^r` (6 Dec 2026)

- **Status.** Lean, standard axioms. `S75/TateFactorGauss.lean` and `S75/ExplicitFormula.lean` (account
  `docs/ZETA-TATE-CONSOLIDATION.md` §7.11, link B1): `ExplicitFormulaFor.twist`,
  `LSeries_normCoeff_vonMangoldt_gauss`, `normCoeff_vonMangoldt_gauss`, `tatePart_explicitFormula`.
- **Statement.**
  - The Tate twist of any explicit formula: testing against `u(x)eʲˣ` moves the zeros to `ρ + j` and the prime
    coefficients to `a(m)mʲ`, `b(m)m⁻ʲ`.
  - Over `ℤ[i]`, `Σ_{N𝔞 = n} Λ(𝔞) = Λ(n)(1 + χ₋₄(n))`, from S62's `ζ_{ℚ(i)} = ζ L(χ₋₄)`.
  - For the Tate part `ζ_{ℚ(i)}(s − 1)^r` of the central object (§2 index, `S62/IdealSum`), `r = rank NS(E_i × E_i) = 4`:
    `r Σ_ρ m_ρ û(ρ + 1) = r(û(1) + û(2) + arch_{ℚ(i)}(u eˣ) − prime side with coefficients mΛ(m)(1 + χ₋₄(m)))`.
- **Classical link.** Our links reached Dedekind's factorisation `ζ_{ℚ(i)} = ζ L(χ₋₄)` with the decomposition law in
  `ℤ[i]` (Fermat, Gauss) as an identity of prime sides, Weil's explicit formula (1952) for `ζ_{ℚ(i)}(s − 1)`, and
  Tate's conjecture on the order of the pole (Tate 1965), proved for `E_i × E_i` in S62, as the polar coefficient.
- **Could parallel.**
  - With non-zero infinity type (account §8 proposal), the factor `L(ψ, s)²`, and so the explicit formula of the whole
    central object by `sum_primeSide`.
  - `E_i × E_ρ` and `E_ρ × E_ρ` (S67): the same link with `ζ_{ℚ(ρ)} = ζ L(χ₋₃)` and their NS ranks.

### 1.99 The stereographic Hopfion and modular knots: divergence by conformal weight, linking by `Ψ` (6 Dec 2026)

- **Status.** Lean, standard axioms: `S73/Hopfion.lean` (`trace_fderiv_field`,
  `isSolenoidalOn_field`, `trace_fderiv_field_eq_zero_iff`, `isSolenoidalOn_hopfion`,
  `norm_sq_poly`, `hasDerivAt_stereo_flow`) and `S73/ModularKnots.lean` (`dedekindSum_one_left`,
  `rademacherPsi_T_pow_mul_R_pow`, `rademacherPsi_R_pow_mul_T_pow`). Scripts, exact where
  asserted: `s73_hopfion_helicity.py`, `s73_ghys_linking.py`. S73-PLAN §9.4.
- **Statement.**
  - For `w(x) = (1 − |x|²)n + 2Jx + 2⟨n, x⟩x` with `⟨x, Jx⟩ = 0` in dimension `d`,
    `div(w/(1 + |x|²)^k) = 2(d − k)⟨n, x⟩/(1 + |x|²)^k`. So `k = d` exactly, and in `ℝ³` this is
    Kamchatnov's Hopfion, divergence free in TauCeti's weak sense.
  - Stereographic projection carries the Hopf flow on `S³` to integral curves of `½w`.
  - `curl(w/(4(1 + r²)²)) = u`, and `∫ A · u = π²/16 = Φ²` with flux `Φ = π/4` and linking number
    `1` [script, exact]. `∫ u · ω = 5π²/16` measures vortex lines, not streamlines.
  - Rademacher's `Ψ(LⁿRᵐ) = Ψ(RᵐLⁿ) = n − m` [Lean]. `Ψ = #L − #R` on all positive words of
    length ≤ 8, and `Ψ(A)` equals the linking number of the modular knot with the trefoil
    (winding of `arg Δ`; Gauss integral where resolved) [script].
- **Classical link.** Kamchatnov (1982); Moffatt (1969) and Arnold (1974), helicity as linking;
  Ghys (ICM 2006), modular knots and the Rademacher function; Dedekind reciprocity (Apostol 3.7,
  TauCeti). Our links: the exponent `3` is the conformal weight, so the exponent-2 field is the
  vector potential of the exponent-3 one; and the corpus's eta-multiplier integer `Φ` (S54) is a
  linking number in the flow on lattices of 1.49.
- **Could parallel.**
  - *Helicity conservation* for the inviscid Galerkin flow (1.96): the triple product
    `(ω_p × u_q) · ω_r` is antisymmetric under `p ↔ r`, the same kind of involution. Done in
    1.104 (6 Dec 2026).
  - *Blow-up and linking*: in a blow-up scenario that concentrates helicity, the helicity would
    be read as linking (PHYSICS-LINKS A30). For the Hopfion, `∫ A · u` is fixed by the topology.
  - *Genus two*: §8.4's question, the link of `χ₁₀ = 0` in its circle bundle, would put an
    analogue of `Ψ` on `Sp(4, ℤ)` (to be modelled, not asserted).

### 1.100 One explicit formula: Dirichlet, class group and ray class, and the zeros of `ξ_{ℚ(ζ₁₂)}` as four `ξ(χ)` (6 Dec 2026)

- **Status.** Lean, standard axioms (account `docs/ZETA-TATE-CONSOLIDATION.md` §7.12, link B2):
  `S75/RayDirichletExplicit.lean` (`dirichletExplicitFormula_of_rayClass`,
  `rieszCoeff_toPrimitiveRayClassCharacter`), `S75/ClassEpsteinLink.lean` (`classL_eq_heckeLFunctionC`,
  `heckeClassExplicitFormula_classL`), `S75/KurodaPrimeSide.lean` (`normCoeff_vonMangoldt_twelve`,
  `dedekindExplicitFormula_twelve`, `kuroda_primeSide`), `S75/TwelveZeros.lean` (`rayArchSide_complex`,
  `dedekindArchSide_twelve`, `zeroSide_twelve`).
- **Statement.**
  - The Dirichlet explicit formula is the ray class formula of 1.92 at `K = ℚ`: the ray completion is `N^{s/2}Λ(χ, s)`
    and `Σ_{N𝔞 = n} ψ(𝔞)Λ(𝔞) = χ(n)Λ(n)`. With the class group case (conductor `1`) the three formulas are one.
  - S42's Epstein continuation `Σ_c χ(c)ζ(s, c)` is TauCeti's Hecke `L(s, χ)` off `s = 1`, so §7.9's formula is a sum
    over its zeros. Their completions agree too, `ξ_χ = 2 Σ_c χ(c) ξ(s, c)`: S42's `ξ(1 − s) = ξ(s)` (planar
    rotation) and Hecke's `ξ_χ(1 − s) = W(χ) ξ_{χ⁻¹}(s)` (TauCeti's dual lattices) are one equation,
    `W(χ) ξ_{χ⁻¹} = ξ_χ` (account §7.14, `ClassEpsteinLink.lean`, cd35002).
  - One complex place is one even and one odd real place in the archimedean kernel (digamma duplication). With
    `d = 144 = 1·4·3·12` and Kuroda-type additivity of `−L′/L`, the zero side of `ζ_{ℚ(ζ₁₂)}` is the sum of those of
    `ζ`, `L(χ₋₄)`, `L(χ₋₃)`, `L(χ₁₂)`: the zeros of `ξ_{ℚ(ζ₁₂)}` are those of the four `ξ(χ)`, with multiplicity, as
    Weil distributions.
- **Classical link.** Our links reached Weil (1952), who treats the Dirichlet and Hecke formulas as one; Hecke's
  class group `L`-functions as combinations of Epstein zeta functions; Dedekind's `ζ_K = Π_χ L(s, χ)` for abelian
  fields and Kuroda's relation (1950), at the prime sides; Legendre's duplication formula as `Γ_ℂ = Γ_ℝ(s)Γ_ℝ(s + 1)`.
- **Could parallel.**
  - Every abelian field: the same subtraction gives the zeros of `ξ_K` as those of its Dirichlet `ξ(χ)`, once `d_K` is
    the product of the conductors (conductor–discriminant formula).
  - S71's splitting of `χ²` over `ℚ(ζ₁₂)` is multiplicative in the character and has no additive form here; it would
    enter through `L(χ², s)` with non-zero infinity type (account §8 proposal).

### 1.101 Hecke's theta inversion is the Weil `S` of the lattice `√2 · 𝓞_K` (6 Dec 2026)

- **Status.** Lean, standard axioms (account `docs/ZETA-TATE-CONSOLIDATION.md` §7.13, link B4):
  `S75/HeckeWeilS.lean` (`isEven_sqrtTwoLattice`, `card_discriminantGroup_sqrtTwoLattice`,
  `thetaSeries_sqrtTwoLattice`, `latticeTheta_one_inv`, `sum_thetaVec_eq_latticeTheta_dualOne`,
  `thetaSeries_dual_sqrtTwoLattice`), importing S76's `Braiding/LatticeTheta.lean` unchanged.
- **Statement.**
  - For `K` imaginary quadratic, `L = √2 · 𝓞_K` with the trace form `Tr(a b̄)` is an even lattice with `|A_L| = |d_K|`,
    and `θ_L(is/2)` is Hecke's `θ(𝓞_K, s)`.
  - Hecke's theta inversion at the trivial character and the `0`-row of the Weil `S` (1.90's lattice theta vector)
    are two inversions of the same function. Comparing them: `Σ_{a ∈ A_L} θ_a(is/2) = θ(𝔡⁻¹, s)`, and
    `θ_{L^∨}(is/2) = θ(𝔡⁻¹, s)`. The discriminant cosets assemble to the theta series of the inverse different,
    without computing the dual lattice.
- **Classical link.** Our links reached Hecke's theta inversion (1920) as the `S`-matrix of Weil's representation
  (1964) for the norm form, and Dedekind's inverse different as the trace dual of `𝓞_K`. For `ℚ(i)` the lattice is
  `A₁ ⊕ A₁`; for `ℚ(ρ)` it is `A₂`, whose discriminant form is S76's `A₂` braiding.
- **Could parallel.**
  - Ray class characters: Hecke's inversion for `χ ≠ 1` (account §7.10) should be the `S`-row of the theta vector
    twisted by `χ` on `A_L`-cosets of an ideal lattice, with the Gauss sum as the `S`-entry.
  - Real quadratic and higher-degree `K`: the trace form is indefinite or of higher rank; the same comparison needs a
    Siegel-type theta vector in place of S76's positive definite one.

### 1.102 The four curves `ℓ`-adically: three over `ℚ`, one over `ℚ(i)`, and Hodge = Tate over `ℚ(i)` (6 Dec 2026)

- **Status.** Lean, standard axioms (account `docs/ZETA-TATE-CONSOLIDATION.md` §6.5, link C2): `S75/TateGaussEtale.lean`
  (`conjClass_classGraphI`, `fourCurves_galoisAct`, `fourCurves_rat_etale`, `tate_EiEi_gauss_etale`,
  `mem_galoisInv_oddPrimes_iff_etale`, `mem_galoisInv_splitPrimes_iff_etale`), on 1.71's `ℓ`-adic realisation of
  `NS(E_i × E_i)`.
- **Statement.**
  - Galois acts on the realisations of S43's four curves as follows. `E × 0`, `0 × E` and `Δ` are fixed by
    `Gal(ℚ̄/ℚ)`. `Γ_i` goes to `Γ_{−i} = 2[E × 0] + 2[0 × E] − Γ_i` under any `σ` that moves `√−1`.
  - Over `ℚ(i)` every class is fixed, so the Tate classes are all of `NS`. Their rank is the pole order of
    `L(H²/ℚ(i), s)` at `s = 2` and the dimension of the rational Hodge classes, `4 = 4 = 4`. Over `ℚ` the rank drops
    to 3.
  - S62's modelled Frobenius action has the same invariants as the genuine one, over `ℚ` and over `ℚ(i)`.
- **Classical link.** Our link reached Tate's conjecture for divisors on `E_i × E_i`, at the level of classes, with the
  genuine `ℓ`-adic action. Classically this case is covered by Faltings's theorem (1983).
- **Could parallel.**
  - `E_ρ × E_ρ`: the same three-plus-one split with `Γ_ρ`, once a `ℤ[ρ]` action on `y² = x³ + 1` is in TauCeti's
    `CMAction` (account §6.4).
  - The key fact "four curves give everything": the split of the four curves by the field of definition is the
    Galois face of S43's base case.

### 1.103 The Weil `S` and `T` of `n` semions are the MacWilliams and Gleason substitutions (6 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/CodeMacWilliams.lean` (S76, account
  `docs/S76-BRAIDINGS.md` §1g): `sum_weilS_subgroup`, `weilS_wordWeight`, `weilT_wordWeight`,
  `sum_wordWeight_add_sub`, `card_mul_card_orthogonalComplement_semions`, `sum_wordWeight_gleasonS`,
  `sum_wordWeight_gleasonT`, `gaussSign_semions`, `eight_dvd_card_of_lagrangian`,
  `thetaCoset_codeZero`, `thetaSeries_codeLattice_eq_wordWeight`.
- **Statement.**
  - `n` semions are `(ℤ/2)^ι` with `q(a) = wt(a)/4`, the discriminant module of `A(0) = √2 ℤⁿ`. On
    the weight functions `g_{X,Y}(a) = X^{n − wt a} Y^{wt a}`: `S g_{X,Y} = 2^{−n/2} g_{X+Y, X−Y}`
    and `T g_{X,Y} = g_{X, iY}`. Per coordinate these are the Hadamard matrix and `diag(1, i)`.
  - Poisson over any subgroup, `Σ_H S g = |A|^{−1/2} |H| Σ_{H^⊥} g` (for isotropic `H` the `0`-row
    of 1.94's `R S_A = S_B R`). With `g = g_{X,Y}` it is MacWilliams for every binary code, and
    `|C| |C^⊥| = 2^n` at `X = Y = 1`. Self-dual codes are `S`-invariant, doubly even codes
    `T`-invariant (Gleason).
  - The central charge of `n` semions is `n mod 8`; a Type II code is a Lagrangian, so `8 ∣ n`.
  - Theta side: `θ_{c̃ + A(0)} = θ₃(2τ)^{n − wt c} θ₂(2τ)^{wt c}`, so the theta vector of `A(0)` on
    the glue classes is `g_{θ₃(2τ), θ₂(2τ)}`, and condensing along a doubly even code (1.97) gives
    `Θ_{A(C)} = W_C(θ₃(2τ), θ₂(2τ))`.
- **Classical link.** Our links reached MacWilliams' identity (1963) as Poisson summation for the
  Weil `S`, Gleason's invariances (1970) as the `S` and `T` of a braiding, `8 ∣ n` for Type II codes
  as a central charge, Broué–Enguehard's theta formula for Construction A (1972) as condensation,
  and the Clifford–Weil group of Type II binary codes (Nebe–Rains–Sloane 2006 `[memory]`). TauCeti
  proves MacWilliams by character sums, both invariances as polynomial identities and `8 ∣ n` from
  them; ours are recomputations by another route (calibration).
- **Could parallel.**
  - Identify 1.90's `latticeModule` of `A(0)` with `semions ι`. Then the theta vector of `A(0)` is
    `g_{θ₃(2τ), θ₂(2τ)}` on all of `A`, its `S`-law is the inversion of `θ₂(2τ)`, `θ₃(2τ)`, and
    the condensed laws give the modularity of `W_C(θ₃(2τ), θ₂(2τ))` for Type II `C` from the
    coding side. Gleason's theorem (Type II enumerators are polynomials in `W_{H₈}`, `W_{G₂₄}`)
    would then sit over `ℂ[E₄, Δ]` (Broué–Enguehard).
  - S75's 1.101 (Hecke's theta inversion as the Weil `S` of `√2 · 𝓞_K`): ternary codes on `A₂`
    (`ℤ/3`, `q = e(1/3)`), with Gleason's ternary invariance `Y ↦ ωY`, and `ℤ[i]`-codes.
  - Quantum codes: `n` semions as `n` qubits, the Weil representation as the Clifford group on
    `(ℂ²)^{⊗n}` (PHYSICS-LINKS A37).

### 1.104 Galerkin truncations conserve helicity: the Lamb form and two triad involutions (6 Dec 2026)

- **Status.** Lean, standard axioms. `S73/GalerkinHelicity.lean` (S73-PLAN §9.5):
  `transfer_eq_zero`, `transfer_leray_eq_zero`, `hasDerivAt_helicity`, `helicity_const`,
  `lamb_term`, `sum_comp_involution`, `helicity_beltrami`. Calibration
  `s73_galerkin_helicity.py` (floats, not asserted).
- **Statement.**
  - For a real divergence-free finite Fourier sum `u` on `T³` with modes `S`,
    `∑_{k ∈ S} B_k · conj ω̂_k = 0`, where `B = (u·∇)u` and `ω̂_k = i k × û_k`. This also holds
    after the Leray projection.
  - Along the Galerkin system `û_k' = −P_kB_k − ν|k|²û_k`,
    `H' = −2ν ∑ |k|² Re(û_k · conj ω̂_k)`. So `H = (2π)⁻³∫ u · ω` is conserved when `ν = 0`.
  - The Beltrami mode `(sin x₃, cos x₃, 0)` is a witness with `H = 1`.
- **Classical link.** Moreau (1961), Moffatt (1969): Euler conserves helicity. Kraichnan (1973):
  so does the truncated system. Waleffe (1992): helical triads. Our link:
  - energy (1.96) used one transposition of the triad `(p, q, r)`;
  - helicity uses two, `p ↔ q` to reach the Lamb form `ω × u + ∇|u|²/2` and `p ↔ r` for the
    triple product `(ω̂_p × û_q) · ω̂_r`;
  - together they generate the `S₃` of the triad.
- **Could parallel.**
  - *Linking* (1.99): for a Galerkin field whose streamlines close, the conserved `H` is a
    linking number times flux². The Hopfion is not a Galerkin field on `T³`, so this is a
    parallel only.
  - *Shell models*: helical shell models (Sabra and its helical variants) keep a second quadratic
    invariant. In this language that is a second involution on the nearest-neighbour triads of
    `DyadicShell` (1.95).

### 1.105 The theta vector of `A(0)` is the semion weight function: Jacobi's inversion and Type II modularity are MacWilliams and Gleason (6 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/CodeMacWilliams.lean` (S76, account
  `docs/S76-BRAIDINGS.md` §1g, "Joined to the theta vector"): `semionsIsometry`,
  `thetaVec_semionsIsometry`, `weilS_isometry_apply`, `wordWeight_cosetTheta_S_smul`,
  `wordWeight_cosetTheta_one_vadd`, `cosetTheta_S_smul_two`, `thetaSeries_codeLattice_S_smul`,
  `thetaSeries_codeLattice_one_vadd`, `thetaSeries_hamming8_S_smul`.
- **Statement.**
  - The module of 1.90's theta vector of `A(0) = √2 ℤⁿ` is `n` semions (TauCeti's reduction mod 2
    and real-model isometry), and the theta vector is the weight function:
    `Θ_{A(0)}(τ)(c) = θ₃(2τ)^{n − wt c} θ₂(2τ)^{wt c}` on every class.
  - The Weil operators are natural for isometries, so 1.90's laws become, with `A = θ₃(2τ)`,
    `B = θ₂(2τ)` and `n = 2k`: `g_{A,B}(τ + 1) = g_{A, iB}(τ)` and
    `g_{A,B}(−1/τ) = (−i)^k τ^k 2^{−n/2} g_{A+B, A−B}(τ)`. At `n = 2`:
    `A(−1/τ)² = (−iτ/2)(A + B)²` and the like.
  - Condensed along a Type II code (1.94, 1.97), Gleason's invariances (1.103) close the laws:
    `Θ_{A(C)}(−1/τ) = (−i)^k τ^k Θ_{A(C)}(τ)`, `Θ_{A(C)}(τ + 1) = Θ_{A(C)}(τ)`. For `H₈`:
    `Θ_{E₈}(−1/τ) = τ⁴ Θ_{E₈}(τ)`.
- **Classical link.** Our links reached Jacobi's inversion of `θ₃` (squared, split by parity),
  and Broué–Enguehard's theorem (1972 `[memory]`) that the theta series of Construction A of a
  Type II code is modular of weight `n/2` because its weight enumerator is Gleason invariant.
  TauCeti proves the modularity of theta series of even unimodular lattices analytically; this
  route is through the braiding of `n` semions (calibration for the lattice statement).
- **Could parallel.**
  - Odd `n`: the half-integral weight `S`-law (`Mp₂(ℤ)`, open in S76 §6).
  - Codes over `ℤ/m`, `m` even: TauCeti's `discriminantQuadraticIsometry` is for every even `m`;
    the weight function becomes a complete weight enumerator, `S` its MacWilliams transform.
  - Gleason's theorem itself (Type II enumerators lie in `ℂ[W_{H₈}, W_{G₂₄}]`) against
    `M_*(SL₂(ℤ)) = ℂ[E₄, E₆]`: the image of the condensation map.

### 1.106 The ladder `ρ = 2 + rank Hom` read arithmetically: over `F` by the Tate module, over `𝔽_q` by Frobenius (6 Dec 2026)

- **Status.** Lean, standard axioms (account `docs/ZETA-TATE-CONSOLIDATION.md` §6.6–§6.7, link C2):
  `S75/ArithmeticLadder.lean` (`endOver`, `tateGauss_galois_iff`, `etaleInvEquiv`, `finrank_etaleInv`,
  `ladder_rat_etale`) and `S75/MixedLadder.lean` (`homLattice_I_rho_eq_bot`, `rootMultiplicity_h2Mixed_eleven`,
  `tateCount_eleven`, `ladder_EiErho`), on S51's ladder (`finrank_hodgeClasses_prod`) and the `ℓ`-adic
  realisation of 1.71 and 1.102.
- **Statement.**
  - For `E_i × E_i` over a field `F`: `T_ℓ[α]` is Galois-equivariant iff `α ∈ End_F(E_i)`. The classes with
    Galois-fixed realisation are `ℤ² × End_F`, so `ρ_F = 2 + rank End_F`: `3` over `ℚ`, `4` over `ℚ(i)`.
  - For `E_i × E_ρ`: `Hom = 0`, the bottom rung over `ℂ`. The eigenvalue `p` of `Frob_p` on `H²` has multiplicity `2`
    off `p ≡ 11 (mod 12)` and `4` on it. Over `𝔽_{p²}` the counts are `2` and `6 = b₂`.
- **Classical link.** Our links reached the shape of Tate's isogeny theorem (Tate 1966 over finite fields, Faltings
  1983 over number fields) for the endomorphisms from `ℤ[i]`, and, with Tate's theorem read as `ρ(𝔽_q) =`
  multiplicity of `q`, Deuring's supersingular reductions and Shioda's supersingular surfaces (`ρ = b₂`).
- **Could parallel.**
  - `E_ρ × E_ρ` over `ℚ` and `ℚ(√−3)`, once `ℤ[ρ]` acts through TauCeti's `CMAction` (account §6.4).
  - The ladder for `Eⁿ`: `ρ_F(Eⁿ) = n + (n choose 2)·rank End_F`, the `n × n` Hermitian matrices over `End_F`.

### 1.107 A glue group is a braiding: `Λ²ℤ⁴/(NS ⊕ T)` for `E_i × E_{Ni}` is `⟨2N⟩ ⊕ ⟨2N⟩` (6 Dec 2026)

- **Status.** Lean, standard axioms (account §6.8, link C2): `S75/GlueBraiding.lean` (`glue_eq_wedgeZ`,
  `nsProj_halfNorm`, `exp_nsProj_halfNorm`, `sum_glueForm_eq`, `glue_braiding`, `glue_braiding_four`), joining S48's
  `GlueIndex` to S76's `rankOneModule` (1.90, 1.94).
- **Statement.** S48's glue map is the pairing with `T` modulo `2N`, the projection to the discriminant group of `T`.
  The half-norm of the `NS`-component, read through the glue, is `e(μ²/4N)e(ν²/4N)`, S76's rank-one braiding twice.
  The Gauss sum is `2N·i`, central charge `2`. At `N = 4` (S43's gap) the glue group has order `64` and Gauss sum `8i`.
- **Classical link.** Our link reached Nikulin's gluing (1979), `A_NS ≅ A_T` with `q_NS = −q_T`, in coordinates. It
  also reached the transcendental lattice of a singular abelian surface as a binary form (Shioda–Mitani 1974), and
  Milgram's formula.
- **Could parallel.**
  - Condensation (1.94) on the indefinite side: `H² = U³` as `NS ⊕ T` condensed along the graph of the anti-isometry.
  - `E_ρ × E_{Nρ}`: `T` with the `A₂` form scaled, and its glue group as S76's `A₂` braiding.

### 1.108 `E_i` is the genus-one Weil-type curve: `σ(x, y) = (−x, iy)` in every genus (6 Dec 2026)

- **Status.** Lean, standard axioms (account §6.9, link C2): `S75/WeilTypeCurve.lean` (`onWeilCurve_weilAut`,
  `pointMap_gaussCM_eq_weilAut`, `map_weilAut_of_ne`, `mapSemilinear_weilForm`, `weilSignature_eq_iff`), joining S44
  stage 5 to TauCeti's `[i]` and S75's `GaussianCM`.
- **Statement.** `y² = x·h(x²)` carries `σ_c(x, y) = (−x, cy)`, `c² = −1`. Its square is the hyperelliptic involution.
  For `h = t + a₄` the curve is `y² = x³ + a₄x` and `σ_ι` is TauCeti's `[i]`. Galois conjugates `σ_c` to `σ_{τc}`.
  `σ*(xᵏ dx/y) = (−1)ᵏ c · xᵏ dx/y`, so the counts of the two eigenvalues among `k < g` are `(⌈g/2⌉, ⌊g/2⌋)`: `(1, 0)`
  at `g = 1` and `(2, 2)` at `g = 4`.
- **Classical link.** Our link reached the CM type of `E_i` and Weil's abelian varieties of Weil type (1977) as two
  members of one family. Under Galois the signature `(p, q)` becomes `(q, p)`, and Weil type is the case it fixes.
- **Could parallel.**
  - `y² = x·h(x³)` with `σ(x, y) = (ρx, ±y)`: `E_ρ`-type at genus one, Eisenstein Weil type higher up.
  - The comparison of Kähler and Weil differentials in TauCeti, which would make the counts the signature on `J(C)`.

### 1.109 Codes over `ℤ/m` are the Weil representation of `(ℤ/m)ⁿ`: complete weight enumerators, MacWilliams, and Type II modularity for every even `m` (6 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/CodeCyclic.lean` (S76, account
  `docs/S76-BRAIDINGS.md` §1h): `weilS_completeWeight`, `weilT_completeWeight`,
  `sum_completeWeight_fourier`, `sum_completeWeight_gleasonS`, `sum_completeWeight_gleasonT`,
  `gaussSign_cyclicPower`, `eight_dvd_card_of_lagrangian_cyclic`, `thetaVec_cyclicIsometry`,
  `completeWeight_cyclicTheta_S_smul`, `cyclicTheta_S_smul_mul`,
  `thetaSeries_codeLattice_S_smul_cyclic`, `thetaSeries_klemm_S_smul`.
- **Statement.**
  - For even `m`, `(ℤ/m)ⁿ` with `q(a) = Σ a_i²/2m` is the discriminant module of `√m ℤⁿ`, and its
    Weil `S` acts on complete weight functions `cwe_X(a) = Π X(a_i)` by the Fourier transform of
    the letter function, `X̂(s) = Σ_t e(−st/m) X(t)`, with `T` multiplying `X(t)` by `e(t²/2m)`.
    Poisson over a code is MacWilliams for complete weight enumerators; Gleason's invariances are
    `S` on a self-dual code and `T` on a code with `q = 0`.
  - The central charge of `(ℤ/m)ⁿ` is `n` for every even `m` (Milgram for `√m ℤⁿ`), so a Type II
    code over `ℤ/m` has `8 ∣ n`.
  - The theta vector of `√m ℤⁿ` is `cwe` at the coset theta sums `θ_{m,a}(τ) = Σ_{p ≡ a (m)}
    e^{πiτp²/m}`; its `S`-law is the Fourier transform on `ℤ/m`, and condensed along a Type II
    code it gives `Θ_{A_m(C)}(−1/τ) = (−i)^{n/2} τ^{n/2} Θ_{A_m(C)}(τ)`.
  - Witness: Klemm's codes `K_n ⊂ (ℤ/4)ⁿ` (one parity, sum `0`), self-dual for `4 ∣ n`, with
    `A₄(K_n)` even unimodular for `8 ∣ n`.
  - This is 1.103 and 1.105 with `m` for `2` (`cyclicPower_two`, `wordWeight_eq_completeWeight`,
    `cyclicTheta_two`, all `rfl` or `simp`).
- **Classical link.** Our links reached MacWilliams' identity for complete weight enumerators,
  Type II codes over `ℤ/4` and `ℤ/2k` with their even unimodular lattices (Bonnecaze–Solé–
  Bachoc–Mourrain 1997, Bannai–Dougherty–Harada–Oura 1999 `[memory]`), and Klemm's codes `K_n`
  (1989 `[memory]`). TauCeti has the Hamming MacWilliams identity over `ℤ/m` and the Construction A
  criteria; the complete weight enumerator, the Weil-representation route and the central-charge
  proof of `8 ∣ n` over `ℤ/m` are ours.
- **Could parallel.**
  - Odd `m`: the refinement `q(x) = 2⁻¹x²/m` and non-scalar lattices (`A₂` at `m = 3`, ternary
    codes over `ℤ[ω]`), the S76 §6 ternary item.
  - The symmetrised (Lee) enumerator of `ℤ/4` and the Gray map to `(ℤ/2)²ⁿ`: a quotient of the
    Weil representation by the charge conjugation `a ↦ −a`.
  - Gleason's theorem over `ℤ/4` as the invariant ring of the group generated by `S` and `T` on
    `ℂ[ℤ/4]` (Clifford–Weil), against `ℂ[E₄, E₆]`.
  - Physics: `(ℤ/m)ⁿ` with spins `a²/2m` are the sectors of `n` chiral bosons on `√m ℤ`
    (PHYSICS-LINKS A37).

### 1.110 `T³` through the lattice `ℤ³`: heat trace `= θ³`, moments `=` Epstein zeta of `ℤ³`, shell budgets (6 Dec 2026)

- **Status.** Lean, standard axioms. Files `S73/LatticeHeat`, `LatticeShells`, `LatticeEpstein`
  and `LatticeGalerkin` (S73-PLAN §10). Main results:
  - `hasSum_theta3`, `theta3_inv`, `tendsto_rpow_mul_theta3`, `halfIntegralLaw_thetaCube`;
  - `hasSum_r3`, `r3_eight_mul_add_seven`, `r3_four_mul`, `r3_eq_hurwitz` (`n < 32`);
  - `completedZ3_sub`, `completedZ3_eq`, `mellin_heatMoment`;
  - `card_ball`, `hasDerivAt_shellEnergy`, `sum_shellTransfer` and the helicity versions.
  Calibration `s73_lattice_galerkin.py`.
- **Statement.**
  - `∑_{k∈ℤ³} e^{−πt|k|²} = θ(it)³ = ∑ r₃(n)e^{−πtn}`, of weight `3/2` under `t ↦ 1/t` and on
    `Γ₀(4)`.
  - `r₃(n) = 12(H(4n) − 2H(n))`, checked for `n < 32`.
  - `Λ(s) = π^{−s}Γ(s)∑ r₃(n)n^{−s}` satisfies `Λ(3/2 − s) = Λ(s)`.
  - The heat-flow moments satisfy `∫τ^{w−1}M_σ(τ)dτ = Γ(w)(2ν)^{−w}∑ r₃(n)n^{σ−w}`.
  - On lattice balls the Galerkin flow has shell budgets `E_n' = T_n − 2νnE_n` with
    `∑T_n = 0`, and the same for helicity.
- **Classical link.**
  - Jacobi; Riemann's second proof; Epstein (1903); Weyl (1911).
  - Gauss (1801) and Legendre on three squares, in Zagier's weight-`3/2` form (1975).
  - Shell-to-shell transfer (Domaradzki–Rogallo 1990).
  - Our link: the Mellin transform in time sends the moments of the linear flow on `T³` to the
    Epstein zeta function of `ℤ³`, whose coefficients are Hurwitz class numbers.
  - The nonlinearity enters only through the transfers `T_n`. These are not functions of the
    shell totals: the script shows a phase rotation with the same `E_n` and different `T_n`.
- **Could parallel.**
  - *Odd rank*: weight `3/2` is S76's open "odd `n`, `Mp₂(ℤ)`" item. The theta vector of `ℤ³`
    under the Weil representation would be the braiding-side reading of `theta3_inv`.
  - *Log-periodic poles* (§5 (iii), L5): a discretely self-similar `M_σ(τ)` gives a vertical
    line of poles in the Mellin variable. The Epstein pole at `σ + 3/2` is the self-similar (Weyl)
    case with no oscillation.
  - *Class numbers and S66*: `H` here is the same Hurwitz class number as in `Hub/HurwitzTower`,
    so S66's `H(n₀f²) = h_K·((μχ) ⋆ σ₁)(f)` would give `r₃` on each square class `n₀f²` from
    `h_K` and `χ`.

### 1.111 Odd rank: `Mp₂(ℤ)` as `⟨s, r | s⁸, s² = r³⟩`, the Weil representation on it, theta vectors of every rank, and the `24` of `η` (6 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/Metaplectic.lean` and
  `TauTrack/Braiding/MetaplecticExamples.lean` (S76, account `docs/S76-BRAIDINGS.md` §1i):
  `toSL_eq_one_iff`, `s_pow_four_ne_one`, `not_exists_section`, `weilRep`,
  `exists_weilRep_eq_comp_toSL_iff`, `exists_eq_etaChar_pow`, `etaChar_pow_eq_one_iff`,
  `slashS_pow_eight`, `slashS_sq_eq_slashR_cube`, `mslash_eq_self`, `thetaVec_S_smul_cpow`,
  `gaussSign_latticeModule`, `thetaVec_mslash`, `weilRep_latticeModule_s_pow_four`,
  `wordWeight_cosetTheta_S_smul_cpow`, `thetaVec_aZero_mslash`, `thetaVec_fin_three_zero`,
  `jacobiTheta_cube_S_smul`, `eta_mslash`.
- **Statement.**
  - TauCeti presents `SL(2, ℤ)` as `⟨s, r | s⁴, s² = r³⟩` (`r = ST`). Relaxing `s⁴` to `s⁸`
    gives `Mp₂(ℤ)`: the projection to `SL(2, ℤ)` has kernel `{1, s⁴}`, `s⁴ ≠ 1`, and there is
    no section.
  - For every nondegenerate finite quadratic module with Gauss-sum invariant `σ`, `s ↦ e(−σ/8) S`,
    `t ↦ T` is a representation of `Mp₂(ℤ)`. It factors through `SL(2, ℤ)` exactly when
    `4σ = 0`. So the semion and every even lattice of odd rank are genuinely metaplectic.
  - In weight `k/2`, with the principal `√τ`, the slash operators of `s` and `r` satisfy the
    relations of `Mp₂(ℤ)`, because `√τ √(−1/τ) = i` and `√(τ+1) √(Rτ+1) √(R²τ+1) = i`.
  - The theta vector of an even lattice of any rank `n` is invariant under this action with its
    Weil representation (inversion in every rank by Poisson, `σ = n` by Milgram). For `√2 ℤ³` its
    `0`-component is `θ(2τ)³ = Σ r₃(n) qⁿ`, the heat trace of `T³`, and the other seven are the
    boxes `ℤ³ + c/2`.
  - Every character of `Mp₂(ℤ)` is a power of `η`'s (`s ↦ e(−1/8)`, `t ↦ e(1/24)`), and that
    character has order `24`; `η` is invariant in weight `1/2`.
- **Classical link.** Our links reached the presentation of `Mp₂(ℤ)` by `S`, `T` with
  `S² = (ST)³`, `S⁸ = 1`, the Weil representation of a discriminant form and its descent to
  `SL(2, ℤ)` for even signature, and the theta series of an even lattice as a vector-valued
  modular form of weight `n/2` for it (Borcherds 1998, Bruinier 2002 `[memory]`); the multiplier
  of `η` and `Mp₂(ℤ)ᵃᵇ ≅ ℤ/24` (Dedekind, Rademacher `[memory]`). The public Tones formalisation
  listed the multiplier of `η` as not included. Mp₂(ℤ) through TauCeti's presentation, and
  the automorphy factors by the first-quadrant argument, are our route; PaperLib's analytic
  metaplectic group was not used.
- **Could parallel.**
  - The plus-space components of §1c and `⟨2N⟩` (rank one, odd): the pairing of a Jacobi form's
    theta decomposition, now possible in weight `k − 1/2`.
  - Kohnen's plus space and Shimura's lift through the Weil representation of `⟨2N⟩`
    (GENUS-TWO-GOALS P2).
  - Navier–Stokes on `T³` (S73 §10): `Mp₂(ℤ)` mixes the heat traces of the eight boxes
    `ℤ³ + c/2` (antiperiodic in the directions where `c_i = 1`) by the Weil representation of three
    semions, with central charge `3`.

### 1.112 Log-periodic poles: a discretely self-similar profile has a vertical line of poles with the profile's Mellin transform as residues; on `ℤ³` the line sits at the Weyl-shifted abscissa (6 Dec 2026)

- **Status.** Lean, standard axioms. Files `S73/LogPeriodic` and `S73/LatticeDyadic`
  (S73-PLAN §10.5). Main results:
  - `shellMoment_dss_div`, `rpow_alpha`, `mellin_lower`, `differentiable_mellin_period`,
    `cpow_eq_one_iff_line`, `tendsto_residue`, `mellin_lower_dss`, `mellin_lower_witness`;
  - `LSeries_r3_dyadic`, `Z3_eq_LSeries`, `Z3_zero`, `tendsto_Z3_residue`, `primZ_line`,
    `dssShell_four_mul`, `LSeries_dssShell`, `differentiableAt_dssCont_dyadic`,
    `tendsto_dssCont_residue`.
  Calibration `s73_log_periodic.py`.
- **Statement.**
  - A two-sided shell chain `a_j(τ) = λ^{−yj}U(ρ^jτ)`, `ρ = λ^{1−y}`, has every moment
    `M_σ(τ) = τ^{−α}P(log τ)` with `α = 2(σ − y)/(1 − y)` and `P` of period `log ρ`.
  - If `f(τ/ρ) = ρ^α f(τ)` on `(0, 1]`, then `∫₀¹ τ^{w−1}f = Q(w)/(1 − ρ^{α−w})` with `Q`, the
    integral over one period, entire. The poles are `α + 2πik/log ρ`, with residues
    `Q(w_k)/log ρ`.
  - On `ℤ³`, `(1 − 4^{−s})∑ r₃(n)n^{−s} = ∑_{4∤m} r₃(m)m^{−s}`, and the continuation of the
    right side vanishes on `(πi/log 2)ℤ`. `Z(0) = −1`, and the residue at `3/2` is `2π`.
  - A spectrum with energy per mode `n^{−α}p(log₄ n)` (so `E(4n) = 4^{−α}E(n)`) has
    `∑ E(n)n^{−s} = ∑ c_j Z(s + α − iθ_j)`. Its poles are `3/2 − α + iθ_k` with residues `2πc_k`,
    and it is regular on the dyadic line `−α + iθ_k`.
  - Numerically, the inviscid dyadic model (`λ = 2`) blows up as such a travelling wave, with
    `ρ = 1.5654101` and `y = 0.3534593 > 1/3`. The Fourier coefficients of its log-periodic
    moments match `Q(w_k)/log ρ` computed from the profile to three or four digits.
- **Classical link.**
  - Discrete scale invariance (Sornette); complex dimensions of self-similar strings
    (Lapidus–van Frankenhuijsen); Poisson summation; renormalised travelling-wave blow-up in
    shell models (Mailybaev 2012).
  - `r₃(4n) = r₃(n)` (Legendre, Gauss); Epstein; Weyl's law (residue `2π = (3/2)·(4π/3)`).
  - Our links: the residues of a self-similar blow-up are the Mellin transform of its profile, so
    the continuation re-encodes the profile (S73-PLAN §10.5, §5 verdict). On `ℤ³` the single pole
    of `Z` pins every dyadic pole line to the Weyl-shifted abscissa, and the lattice's own
    `r₃(4n) = r₃(n)` gives no line at all.
- **Could parallel.**
  - *Odd rank*: the single pole comes from the inversion of `θ³`, the `Mp₂(ℤ)` side of 1.111
    (S76).
  - *Euler factors*: `1 − 4^{−s}` is the Euler-type factor of the dilation `2`, as §9.2's
    lifespan constant was the Euler factor at `λ` (1.93, 1.95).

### 1.113 Harmonic theta series: weight `n/2 + k` with the same Weil representation, by Hecke's identity for isotropic powers; the cube's `P₄` in weight `11/2` (7 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/HarmonicTheta.lean` (S76, account
  `docs/S76-BRAIDINGS.md` §1j): `fourier_powGauss`, `thetaCosetH_S_smul`, `thetaVecH_one_vadd`,
  `thetaVecH_S_smul`, `thetaVecH_mslash`, `sum_thetaVecH_mslash`, `cubeP4_eq_sum`,
  `cubeThetaVecP4_mslash`, `cubeThetaVecP4_zero_int`. The newform identification below is
  numerical calibration (exact rationals), not Lean.
- **Statement.**
  - For `λ = ⟪·, u⟫ + i⟪·, v⟫` with `u + iv` isotropic, in every dimension,
    `𝓕(λ^k e^{−b‖x‖²}) = (−πiλ(ξ)/b)^k 𝓕(e^{−b‖x‖²})`: the operator `∂_u + i∂_v` kills `λ`, so it
    lowers through the Gaussian alone, and it is multiplication by `2πiλ(ξ)` on the Fourier side.
  - For an even lattice `L` of any rank `n`, the theta vector weighted by `λ^k` (or any
    combination of such powers of one degree) is a vector-valued modular form of weight `n/2 + k`
    for `Mp₂(ℤ)` with the Weil representation of `A_L`, the same as for `k = 0` (1.111). The sign
    `(−1)^k` of the inversion is absorbed by `θ_{−a} = (−1)^k θ_a`, which is the charge conjugation
    inside the Weil `S`.
  - On `√2 ℤ³` with the cubic harmonic `P₄ = Σx_a⁴ − (3/5)‖x‖⁴ = (1/10)Σ_{a<b}((x_a + ix_b)⁴ +
    (x_a − ix_b)⁴)`, the weighted vector has weight `11/2`, and its `0`-component is
    `4 Σ_n b(n) qⁿ`, `b(n) = Σ_{‖k‖²=n} P₄(k)`: the degree-four anisotropy of the shells of `ℤ³`.
  - Calibration: `b` is a Hecke eigenform of weight `11/2` whose eigenvalues
    (`λ₃ = −156`, `λ₅ = 870`, `λ₇ = −952`, …) are those of the weight-10 level-2 newform
    `η(z)⁸η(2z)⁸(2E₂(2z) − E₂(z)) = q + 16q² − 156q³ + …`.
- **Classical link.** Our links reached Hecke's identity for harmonic polynomials (Hecke, Bochner,
  Stein–Weiss ch. IV `[memory]`), the modularity of theta series with spherical harmonics in weight
  `n/2 + k` (Hecke, Schoeneberg, Ogg `[memory]`) and its vector-valued form with the Weil
  representation (Borcherds 1998, Thm 4.1 `[memory]`). The cube's series leads to Shimura's
  correspondence, Waldspurger's theorem and Duke's equidistribution of lattice points on spheres
  `[memory]`; those steps are not formalised. The isotropic-power route is TauCeti's planar
  Wirtinger argument (`fourier_pow_mul_cexp_neg_mul_norm_sq`) in any dimension; S42's harmonic
  theta series of `ℤ[i]` and Note 10's planar `K₄` are its rank-two cases.
- **Could parallel.**
  - Navier–Stokes on `T³` (S73 round 7): the shell anisotropy `b(n)` is a Hecke eigenform, so its
    multiplicative structure along rays `n₀m²` is the Euler product of the level-2 newform twisted
    by `χ_{−n₀}`; the return to isotropy of a shell sum becomes a statement about those
    `L`-values.
  - Kohnen's plus space and the Shimura lift through the Weil representation of `⟨2N⟩`
    (GENUS-TWO-GOALS P2): the `P₄` vector of three semions is a worked case in weight `11/2`.
  - Physics: the harmonic weight is the angular momentum `k` of a lattice state; the Weil
    representation does not see it, the weight does (`n/2 + k`).

### 1.114 Hecke rays and the newform on `ℤ³`: Dirichlet `L`-zeros are poles of a ray; quaternion neighbours are Navier–Stokes symmetries whose average shrinks the cubic anisotropy by `a_p/(p⁴(p + 1))` (7 Dec 2026)

- **Status.** Lean, standard axioms. Files `S73/RayEuler`, `S73/QuaternionNeighbours` and
  `S73/LatticeSimilitude` (S73-PLAN §11). Calibration `s73_hecke_rays.py`. Main results:
  - `bell_ray`, `ray_eq`, `LSeries_ray`, `LSeries_ray_one`, `tendsto_norm_rayOne`,
    `ray_one_shell_series`, `tendsto_norm_rayOne_half`;
  - `hurwitz_qx_dvd`, `sum_P4_qact_three` … `sum_P4_qact_thirteen`, `sum_P4_qact_nine`,
    `sum_P4_two_steps`, `sum_neighbours`, `hecke_of_neighbourCount`,
    `hurwitzRecAt_of_neighbourCount`, `heckeB_of_neighbourCount`;
  - `isSimilitude_qmat`, `nonlin_push`, `galerkinSolution_push`, `ensemble_energy`,
    `ensemble_P4_moment`.
  Named inputs are Hurwitz's recursion (`HurwitzRec`) and Pall's neighbour count
  (`NeighbourCount`), with `decide +kernel` witnesses.
- **Statement.**
  - Along a ray `n₀m²`, Hurwitz's recursion makes `r₃` multiplicative in odd `m`:
    `∑_{m odd} r₃(n₀m²)m^{−s} = r₃(n₀)(1 − 2^{−s})ζ(s)(1 − 2^{1−s})ζ(s − 1)/L(s, χ_{−n₀})`. The local
    factor is the virtual Witt vector `[1] + [p] − [χ(p)]`, and `D_log` has its ghost components
    `1 + pⁱ − χ(p)ⁱ`.
  - For `n₀ = 1`, at a zero `ρ` of `L(s, χ₄)` where the numerator is nonzero, the continued ray
    tends to infinity. In the shell variable `n = m²` the pole is at `ρ/2`.
  - For `n₀ ≡ 3 mod 8` the removed Euler factor `1 + 2^{−s}` adds poles at `πi(2k + 1)/log 2`,
    half-way along the dyadic line of 1.112 (script).
  - A quaternion `γ` of norm `p` gives an integer similitude `g`, `gᵀg = p²`. Then
    `v(x, t) = g u(gᵀx, p²t)` solves the Galerkin–Navier–Stokes system with the same `ν` whenever
    `u` does, and Hurwitz quaternions also give integral `g`.
  - Summing a homogeneous `F` over the `8(p + 1)` neighbours is `T(p²)`, given Pall's count:
    - `F = 1` gives Hurwitz's recursion;
    - `F = P₄` gives the weight-`11/2` relation `B(p²n) + (−n/p)p⁴B(n) + p⁹B(n/p²) = λ_pB(n)`.
    The rotation average `λ_p` is the `a_p` of `η(z)⁸η(2z)⁸(2E₂(2z) − E₂(z))` (67 primes, script).
  - The ensemble of a flow's `8(p + 1)` images has anisotropy factor
    `λ_p/(p⁴(p + 1)) = 2√p cos θ_p/(p + 1)` (`−13/27` at `p = 3`). Over `j` non-backtracking steps
    it is `p^{−j/2}(p/(p + 1))(U_j − U_{j−2}/p)(cos θ_p)`, so it leaks at the Ramanujan rate
    `p^{−1/2}` per step.
- **Classical link.**
  - Hurwitz (1907); Venkov (1929) and Pall (1940); Eichler (1955) and Pizer (1980) for Brandt
    matrices as Hecke operators; Shimura (1973) and Cohen (1975).
  - Deligne (1974); Lubotzky–Phillips–Sarnak (1986–88) for Hecke operators on `S²` and the tree;
    Waldspurger and Kohnen–Zagier (1981) `[memory]` for what the newform's twists measure.
  - Our links: the Navier–Stokes symmetries `x ↦ γxγ̄` are the Hecke correspondences of `θ³`. The
    anisotropy factor of their ensemble is the eigenvalue of the weight-10 newform, normalised.
    The rays of `ℤ³` carry the Dirichlet `L`-functions of `ℚ(√−n₀)` in the denominator.
- **Could parallel.**
  - *1.113 (S76 §1j)*: modularity of the `P₄` vector in weight `11/2`. Here the same series is
    reached from the Hecke side.
  - *GENUS-TWO-GOALS P2* (Kohnen's plus space, Waldspurger): `∑ B(n)qⁿ` is a weight-`11/2`
    eigenform on `Γ₀(4)` lifting to level 2, a test case for the Waldspurger step there.
  - *1.112*: the half-shifted poles at `n₀ ≡ 3 mod 8` are the Euler factor at 2 of `χ_{−n₀}`, beside
    the dyadic factor of the lattice.
  - Physics: Lubotzky–Phillips–Sarnak used the same quaternion averages to spread points on `S²`
    optimally, and Sarnak's golden gates use them as gate sets for one qubit `[memory]`. Here they
    act on a fluid's spectrum.

### 1.115 The Shimura lift is a Hurwitz theta series: the Hopf map counts quaternions over a sphere point by `r₂` of its content, and `P₄ ∘ Hopf` has weight `10` (7 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/HopfCount.lean`, `ShimuraLift.lean`,
  `HurwitzTheta.lean` (S76, account `docs/S76-BRAIDINGS.md` §1k): `card_hfib`, `sum_hur_hopf`,
  `sum_hur_eq_lift`, `lift_eq_eulerProduct`, `heckeAt_of_rel`, `hurwitz_eq_eulerProduct`,
  `quatQ_eq_sum`, `hurThetaVec_mslash`, `hasSum_shimuraLift`, `hasSum_eulerProduct`. The
  `T(p²)` relations at every odd prime enter as a hypothesis (`HeckeRel`, witness at `p = 3`);
  S73 discharged it (round 8, 7ac44b5: `S73/JointHecke.heckeRel_P4Z` from Pall's count, 1.116),
  so `hasSum_eulerProduct` holds unconditionally (`JointHecke.joint_weight_ten`); every square
  class is 1.117. The newform identification is calibration.
- **Statement.**
  - `#{γ ∈ 𝒪 : N(γ) = n, γiγ̄ = x} = r₂(c(x))` for every `x ∈ ℤ³` with `|x|² = n²`, `𝒪` the
    Hurwitz order and `c(x)` the content. The fibre of the Hopf map `ℤ[i]² → ℤ³` over a
    primitive point is one `U(1)`-orbit `{(z₀α, w₀ᾱ)}`, and over `c·x₀` it is the `r₂(c)` choices
    of `α` with `N(α) = c`: the Hopf fibration with the circle replaced by Gaussian integers of
    norm `c`.
  - Hence `Σ_{N(γ)=n} F(γiγ̄) = 4 Σ_{d∣n} χ₄(d) d⁴ b_F((n/d)²)` for `F` homogeneous of degree 4:
    the divisor sum of `r₂` is the Shimura lift's twist, so the lift of `Σ b_F(n) qⁿ`
    (weight `11/2`) is the Hurwitz theta series weighted by `F ∘ Hopf`.
  - `P₄ ∘ Hopf` is a combination of 36 isotropic eighth powers (each `y_a ± iy_b` factors into
    two isotropic linear forms orthogonal for the bilinear form), so its theta vector on `√2 ℤ⁴`
    has weight `2 + 8 = 10` for `Mp₂(ℤ)`, and the components `0 + h` (Lipschitz and odd Hurwitz
    quaternions, glued along the isotropic `h`) are `64 Σ A(n) qⁿ`.
  - Given the `T(p²)` relations, `A = b(1) · (1 − 2^{4−s})⁻¹ Π_{p odd} (1 − λ_p p^{−s} +
    p^{9−2s})⁻¹`; numerically `A = 12 a_f` (`n ≤ 400`), `f` the level-2 newform of weight `10`.
- **Classical link.** Our links reached the parametrisation of Pythagorean quadruples (Euler,
  Lebesgue `[memory]`), the quaternion counts over sphere points (Venkov 1929, Pall 1940
  `[memory]`), Shimura's correspondence for `t = 1` (1973) and its realisation by theta series of
  quaternion orders (Eichler; Ponomarev; Niwa and Shintani 1975 `[memory]`). The route is the Hopf
  map on `ℤ[i]²` with Bézout in `ℤ[i]`, S54's `r₂ = 4Σχ₄` and 1.113's harmonic theta vectors.
- **Could parallel.**
  - Navier–Stokes on `T³` (S73): the rotation averages of round 7 are Hecke operators on `b`;
    1.115 lifts them to weight `10`, where the Euler product is a genuine multiplicativity of
    `A(n)`, the shell anisotropy summed over the quaternions above each shell.
  - The Hopf fibration `S³ → S²` with fibre `U(1)`: here the integral version, fibre the Gaussian
    integers of norm `c`; spherical harmonics of degree `ℓ` on `S²` pull back to degree `2ℓ` on
    `S³`, which is the weight doubling `11/2 ↦ 10`.
  - The Weil representation of `D₄ = √2·𝒪` (1.94 gluing): `Θ(0) + Θ(h)` is the `0`-component of
    the glued vector, the route to the scalar `Γ₀(2)` form.

### 1.116 Pall's count is the conic over `𝔽_p`, the rotation average is Klein's tetrahedral invariant: `T(p²)` in weight `11/2` at every odd prime, joined to the weight-`10` lift (7 Dec 2026)

- **Status.** Lean, standard axioms. Files `S73/PallCount.lean`, `S73/RotationAverage.lean`, and
  `S73/JointHecke.lean` (S73-PLAN §12; commits `1e3c300`, `70589bc`, `7ac44b5`). Main results:
  - `neighbourCount_pall`, `card_lipschitz_prime`, `hurwitzRecAt_prime`;
  - `two_mul_sum_P4_qact`, `sum_P4_qact_prime`, `heckeB_all`;
  - `hasSum_cube`, `joint_weight_eleven_halves`, `heckeRel_P4Z`, `joint_weight_ten`,
    `lift_prime`, `sum_hur_prime`.
  The named inputs of 1.114 (Pall's count, Hurwitz's recursion at odd primes) and the hypothesis
  of 1.115 (`HeckeRel` at every odd prime) are now theorems.
- **Statement.**
  - For an odd prime `p` and `|y|² = p²n`, the pairs `(γ, x)` with `N(γ) = p`, `|x|² = n`,
    `γxγ̄ = y` number `8(1 + (−n/p)[p ∣ y] + p[p² ∣ y])`.
    - A quaternion of norm `p` maps `ℤ³` onto an isotropic line of `𝔽_p³`.
    - Each isotropic line comes from exactly eight quaternions, `γ` and `γu`.
    - The neighbours of `y` are the isotropic lines in `y^⊥`: `1 + (−n/p)` of them when the
      plane is nondegenerate, and one when it is tangent.
  - For every `p`, `2∑_{N(γ)=p} P₄(γxγ̄) = (∑_{N(γ)=p} P₄(γe₀γ̄))P₄(x)`.
    - The sum is invariant under the tetrahedral group: right units `i, j, k`, and the 3-cycle
      through the coordinate permutation `σ(a, b, c, d) = (a, d, b, c)` of `ℤ⁴`.
    - The `T`-invariant harmonic quartics are `ℚ·P₄`.
    - For odd `p`, `16` divides the coefficient, so `λ_p = (1/16)∑_{N(γ)=p} P₄(γiγ̄) ∈ ℤ`.
  - Hence `B(p²n) + (−n/p)p⁴B(n) + [p² ∣ n]p⁹B(n/p²) = λ_p B(n)` for all odd `p` and all `n`.
  - **The joint statement.** `Θ_{P₄}` on `√2ℤ³` is modular of weight `11/2`, with
    `Θ_{P₄}(0) = (4/5)∑B(n)qⁿ`. `Θ_{P₄∘Hopf}` on `√2ℤ⁴` is modular of weight `10`, with
    `Θ(0) + Θ(h) = 768∑a(n)qⁿ` and
    `∑a(n)n^{−s} = (1 − 2^{4−s})⁻¹∏_{p odd}(1 − λ_p p^{−s} + p^{9−2s})⁻¹`, unconditionally.
  - At a prime, `A(p) = 12λ_p`, and the Hurwitz sum of `P₄(γiγ̄)` is three times the Lipschitz
    sum.
- **Classical link.** Our links reached the following classical results:
  - Pall (1940) and Venkov (1929) for the neighbour counts;
  - Jacobi (1829) for `r₄(p) = 8(p + 1)`;
  - Hurwitz (1907) for the recursion of `r₃` at every odd prime;
  - Euler and Lagrange (1770) for the descent;
  - Eichler and Brandt for Hecke operators as rotation averages on the definite quaternion
    algebra of discriminant `2`;
  - Klein for the invariants of `T`;
  - Shimura (1973), Niwa and Shintani (1975), and Ponomarev for the lift through quaternionic
    theta series `[memory]`.

  The route ran through the conic over `𝔽_p` with Tau Ceti's quadric point counts, and through
  the invariant theory of `T` with the harmonic theta vectors of 1.113.
- **Could parallel.**
  - Navier–Stokes on `T³` (1.114). The ensemble factor `λ_p/(p⁴(p + 1))` is now defined for
    every odd `p`. The isotropic line of `γ` mod `p` is the direction that the similitude
    `x ↦ γxγ̄` collapses mod `p`, and each `y` has `1 + (−n/p)` such directions in `y^⊥`.
  - The conic `x² + y² + z² = 0` over `𝔽_p` is `ℙ¹`, with its `p + 1` points the `p + 1`
    quaternions of norm `p` up to units. This is the Bruhat–Tits tree's link at a vertex, the
    `(p + 1)`-regular tree of 1.114.
  - Lines in `y^⊥` are the analogue of 1.115's Hopf fibre. Here the fibre is over `𝔽_p`, there it
    is over `ℤ[i]`.

### 1.117 Every square class of a half-integral weight eigenform is one Euler product with a Teichmüller vector removed: the twisted Shimura lift, and `r₃` as its weight-`3/2` case (7 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/ShimuraRay.lean` (every weight
  `e + 3/2`, given the `T(p²)` relations) and `ShimuraRayJoint.lean` (the cube's `P₄`,
  unconditional with S73's `JointHecke.heckeRel_P4Z`, imported read-only);
  `HurwitzTheta.hasSum_twLift`. Account `docs/S76-BRAIDINGS.md` §1l. Names: `ray_eq`, `twLift_eq_eulerProduct`,
  `ray_eq_twInv_mul`, `twLift_mul_eq`, `LSeries_ray`, `LSeries_ray_P4Z`, `hurwitz_twLift`,
  `r3_ray`; `twLift_P4Z`, `ray_P4Z`, `LSeries_ray_P4Z_eq`, `hurwitz_twLift_P4Z`,
  `hasSum_twLift_P4Z`, `twLift_P4Z_two`.
- **Statement.**
  - For `b` with the `T(p²)` relations in weight `e + 3/2` at odd `p` and `b(4n) = λ₂b(n)`, and
    `t` free of odd squares: `b(tm²) = b(t)·H_t(m)` with `H_t` multiplicative, local factor
    `(1 − χ_t(p)pᵉX)/(1 − λ_pX + p^{2e+1}X²)`, `χ_t = (−t/·)` on odd numbers.
  - So `Σ_m b(tm²)m^{−s} = b(t)L(a, s)/L(s − e, χ_t)` (analytically for `P₄` at `Re s > 11`), and
    the twisted lift `A_t = (χ_t(d)dᵉ) ⋆ b(t·□)` is `b(t)·a` for every class: the same Euler
    product `a`, `b(1)A_t = b(t)A_1`.
  - For `P₄`: `48A_t(n) = b(t)Σ_{N(γ)=n} P₄(γiγ̄)` and `768ΣA_t(n)qⁿ = b(t)(Θ(0) + Θ(h))`, so
    every square class lifts to the weight-`10` Hurwitz theta series of 1.115.
  - At `e = 0` the relation is Hurwitz's recursion and `r₃(tm²) = r₃(t)((μχ_t) ⋆ a)(m)` with
    `a = (1 − 2^{1−s})ζ(s)ζ(s − 1)`: S73's ray identity (1.114, odd `m`) for every `m`.
- **Classical link.** Our links reached Shimura's correspondence on every square class, its
  independence of `t`, and the ray as `L(f, s)/L(s − e, χ_t)` (Shimura 1973 `[memory]`), and at
  weight `3/2` Hurwitz's relations for `r₃` (1907) with Cohen's Eisenstein series (1975). The
  route is the Bell series of CauchyDirichlet, the Witt reading of `Hub/LocalFactors`, S73's
  `RayEuler` (owner's pointer to the corpus's twisted Euler factors), and S57's proposal
  (`DIRICHLET-ALGEBRA-STRUCTURE.md` §5 item 4) that weight `3/2` lives on square classes.
- **Could parallel.**
  - Witt vectors (1.89, S57): the ray at `p` is the virtual vector `[α_p] + [β_p] − [χ_t(p)pᵉ]`
    and the lift is Witt addition of `[χ_t(p)pᵉ]`; at `e = 0` this is S73's `[1] + [p] − [χ(p)]`.
  - Waldspurger: the central values `L(f ⊗ χ_{−t}, 5)` live in the generators `b(t)²`, outside
    the Euler product (S57 item 4: the sieve cannot see them). S73's proposal (b) is this for odd
    `D`.
  - Navier–Stokes on `ℤ³` (S73 rounds 7–8): the shell anisotropy of each class `t·□` is `b(t)`
    times one multiplicative profile, so the Dirichlet `L`-zeros of `L(s − 4, χ_t)` are poles of
    every class's ray series (1.114 for `e = 0`).

### 1.118 The level-2 weight-10 newform is `η⁸(z)η⁸(2z)Θ_{D₄}`: its Fricke sign comes from the eta and `E₂` transformations, and its Hecke eigenvalues are the rotation averages (7 Dec 2026)

- **Status.** Lean, standard axioms. File `S73/LevelTwoNewform.lean` (S73-PLAN §13; commit
  `0f6728a`). Main results:
  - `f2`, `coeff_f2_one`, `coeff_f2_two`, `coeff_f2_three`;
  - `f2_fricke`, `normalizedFrickeOperatorCusp_f2`, `frickeCompletedL_f2_ten_sub`;
  - `aLift_odd_prime`, `coeff_of_hurwitz`, `eq_768_f2`, `newform_eigenvalues`, `coeff_f2_prime`.
  The last four take a hypothesis `hF` (values `Θ(0) + Θ(h)`). S76's `thetaQ` discharges it in
  `Braiding/LevelTwoJoint.lean` (`thetaQ_eq`, `coeff_f2`, `coeff_f2_prime`; commits `3ce2c43`,
  `6c0e8cd`, 1.119), so everything here is unconditional.
- **Statement.**
  - `f₂ = η⁸(z)η⁸(2z)·Θ_{D₄}(z) ∈ S₁₀(Γ₀(2))`, with `f₂ = q + 16q² − 156q³ + ⋯`.
  - `f₂(−1/(2z)) = −32z¹⁰f₂(z)`: the eta pair gives `16z⁸`, and `Θ_{D₄} = 2E₂(2z) − E₂(z)` gives
    `−2z²` because the correction terms of `E₂` cancel. So `w₂ = −1`, the root number is
    `i¹⁰w₂ = +1`, and `Λ(10 − s) = Λ(s)`.
  - If `F ∈ S₁₀(Γ₀(2))` has values `Θ(0) + Θ(h)` (1.115), then `F = 768f₂` by Sturm's bound
    (`q⁰, q¹, q²`). Hence `a_n(f₂)` is the Euler product
    `(1 − 2^{4−s})⁻¹∏_{p odd}(1 − λ_p p^{−s} + p^{9−2s})⁻¹` of 1.116, and `a_p(f₂) = λ_p` at
    every odd prime.
- **Classical link.** Our links reached the following classical results:
  - Dedekind for `η`; Hecke and Schoeneberg for `Θ_{D₄}` as a modular form of level `2`;
  - Fricke, and Atkin and Lehner (1970): for `p ∥ N`, `a_p = −p^{k/2−1}w_p` `[memory]`, here
    `16 = −2⁴·(−1)`, with the two sides computed independently (the Euler factor at `2` from the
    Hurwitz lift, `w₂` from the eta and `E₂` transformations);
  - Sturm (1987) for the bound; Hecke for the functional equation;
  - Shimura (1973) for the correspondence from weight `11/2` to weight `10`;
  - the newform `2.10.a.a` of the LMFDB `[memory]`.

  The route ran through S52's eta pairs, Tau Ceti's `D₄` theta series, Fricke functional
  equation and Sturm bound, S56's Euler product coefficients, and round 8's rotation averages.
- **Could parallel.**
  - Navier–Stokes on `T³` (1.114): the ensemble factor `λ_p/(p⁴(p + 1))` is a normalized Hecke
    eigenvalue of a holomorphic newform. Deligne's bound (not in Lean) would give
    `|λ_p|/(p⁴(p + 1)) ≤ 2p^{1/2}/(p + 1)`, the tree rate `p^{−1/2}` of 1.114.
  - Parity (S49): `w₂ = −1` and `i¹⁰ = −1` multiply to the root number `+1`. The weight's sign and
    the level's sign cancel, so `L(f₂, s)` has even order at the centre `s = 5`.
  - S52's eta pairs at other levels times a weight-`2` Eisenstein series of the same level give
    cusp forms of weight `k + 2` in the same way. Which products are eigenforms is a question for
    the eta-quotient monoid (`docs/ETA-MONOID.md`).

### 1.119 The level of a theta series is the order of `T` on the condensed module: `Θ_Q(0) + Θ_Q(h)` is in `S₁₀(Γ₀(2))` because `T² = 1` on the `D₄` discriminant form, and with 1.118 it is `768η⁸(z)η⁸(2z)Θ_{D₄}` (7 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/HurwitzGammaZero.lean` (`3ce2c43`) and
  `Braiding/LevelTwoJoint.lean` (`6c0e8cd`, with S73's `LevelTwoNewform`, imported read-only).
  Account `docs/S76-BRAIDINGS.md` §1m. Names: `mslash_eq_slashSL`, `isotropicRes_comp_weilRep`,
  `glue_weilT_mul_self`, `gamma0_two_le`, `gamma0_two_le_stab`, `mdifferentiable_thetaCosetH`,
  `isZeroAtImInfty_thetaCosetH`, `thetaQ`, `hasSum_thetaQ`; `thetaQ_eq`, `coeff_f2`,
  `coeff_f2_prime`. Also `cubeSum_P4Z_class_seven`, `sq_ray_P4Z` (`ShimuraRayJoint`, `9520836`).
- **Statement.**
  - In even weight `2w` the metaplectic slash of §1i is the `SL(2, ℤ)` slash:
    `F ∣ g = (cτ + d)^{−w}ρ(g)⁻¹F(γτ)`, `γ = toSL g`.
  - For `H` isotropic and `B = H^⊥/H`, condensation `R` intertwines the Weil representations of
    all of `Mp₂(ℤ)`: `Rρ_A(g) = ρ_B(g)R`.
  - For `√2ℤ⁴` and `h = (1, 1, 1, 1)/√2`: `‖γ‖² ≡ ⟪γ, h⟫ (mod 1)` on the dual, so `q ∈ ½ℤ/ℤ` on
    `H^⊥/H` (the `D₄` form) and `T_B² = 1`. Hence `U = ST⁻²S⁻¹` acts trivially on `B`, and
    `Θ_Q(0) + Θ_Q(h) = (RΘ_Q)(0)` is invariant under `Γ₀(2) = ⟨−1, T, U⟩` in weight `10`.
  - Harmonic theta series are holomorphic and vanish at `i∞` in positive degree, so
    `thetaQ ∈ S₁₀(Γ₀(2))` with `q`-expansion `768Σa(n)qⁿ`.
  - With 1.118: `Θ_Q(0) + Θ_Q(h) = 768η⁸(z)η⁸(2z)Θ_{D₄}(z)`, and `a_p(f₂) = λ_p` at every odd
    prime, unconditionally.
  - Waldspurger's coefficient side: `b(tm²) = 0` for `t ≡ 7 (mod 8)`, and
    `b(tm²)² = b(t)²((μχ_tm⁴) ⋆ a)(m)²`, so the formula reduces to squarefree `t`. Calibration
    (Note 10, l-functions-and-physics): `b(t)² = 54.3336…·t^{9/2}L(f ⊗ χ_D, 5)` for squarefree
    `t ≤ 47`, `t ≢ 7 (mod 8)`; not proved.
- **Classical link.** Our links reached the Hecke–Schoeneberg theorem for harmonic theta series
  at level `2` (Schoeneberg 1939, Hecke 1940 `[memory]`), the generation of `Γ₀(2)` (here through
  Kulkarni's Farey symbols, in TauCeti), and, jointly with S73, the newform `2.10.a.a` as the
  Shimura image of the cube's weight-`11/2` form (Shimura 1973, Sturm 1987). Legendre's
  three-square theorem gives the empty classes. Waldspurger (1981) and Kohnen–Zagier (1981) for
  the central values `[memory]`. The route is condensation (S76 §1e) lifted to
  `Mp₂(ℤ)`, the presented group of §1i, and TauCeti's Farey symbol and Poisson summability.
- **Could parallel.**
  - Anyons (S76 §1e): the level is the order of the twist `T` after condensing the boson `h`.
    Four semions have `T` of order `4`; after condensing, `T² = 1`. So the level drops from `4`
    to `2`.
  - Parity (S49): the root number `+1` of 1.118 and the empty classes `t ≡ 7 (mod 8)`, where the
    twisted root number is `−1`, are the two signs of the same functional equation.
  - Other harmonics on `D₄`, and other glue vectors (`E₈ ⊃ D₈`, S76 §1f), give scalar forms by the
    same three steps: the bridge, the intertwiner, and `T`'s order on `H^⊥/H`.

### 1.120 `S₁₀(Γ₀(2))` is a line, and the trace to level one gives `U₂W₂ = −2⁴`: the Fricke sign of `f₂` fixes `a₂ = 16` (7 Dec 2026)

- **Status.** Lean, standard axioms. File `S73/LevelTwoAtkinLehner.lean` (S73-PLAN §14; commits
  `4df08a0`, `a1a08a6`). Main results:
  - `cuspForm_eq_smul_f2`, `finrank_cuspForm_Γ₂_ten`, `apply_f2_eq_smul`;
  - `trace_identity`, `coeff_W2_two_mul`, `atkinLehner_coeff_two`, `atkinLehner_f2`,
    `coeff_f2_two_mul`.
- **Statement.**
  - Every `g ∈ S₁₀(Γ₀(2))` is `a₁(g)f₂`. Proof: `g/η⁸(z)η⁸(2z)` lies in `M₂(Γ₀(2)) = ℂΘ_{D₄}`.
  - The trace of `g` to `SL(2, ℤ)` is `g + g|S + g|ST = 0`. In terms of the normalized Fricke
    operator this reads `g(z) + ((W₂g)(z/2) + (W₂g)((z + 1)/2))/32 = 0`.
  - Hence `a_{2n}(W₂g) = −16a_n(g)` for every `g` and `n`, that is, `U₂W₂ = −2⁴`.
  - A normalized `W₂`-eigenform has `w = ±1` and `a₂ = −2⁴w`. For `f₂`, with `w₂ = −1`, this gives
    `a₂ = 16` and `a_{2n} = 16a_n`.
- **Classical link.** Our links reached the following classical results:
  - Atkin and Lehner (1970), Theorem 3, and Li (1975): `a_p = −p^{k/2−1}w_p` at `p ∥ N`, here by
    the trace to level one (Ogg's route);
  - the dimension formula `dim S₁₀(Γ₀(2)) = 1` `[memory]`, here by S52's division and Sturm in
    weight `2`.

  Tau Ceti proves Atkin–Lehner for its `Newform` structure through Miyake's descent. The route
  here uses Mathlib's `CuspForm.trace` and the vanishing of level-one cusp forms below weight
  `12`.
- **Could parallel.**
  - S76's theta-side Fricke involution (1.121, `Braiding/HurwitzFricke.lean`). There `W₂` is the
    `(1 + i)` similarity of `√2ℤ⁴ + ℤh` under Poisson summation, and it re-derives `w₂ = −1` and
    `a₂ = 16` through `atkinLehner_coeff_two`. `U₂` averages the two half-period translates. On
    the lattice side `U₂W₂` should then be the `(1 + i)`-neighbour sum of the quaternion lattice,
    with eigenvalue `16 = 2⁴` the 2-adic analogue of 1.116's rotation average `λ_p` (not
    formalised).
  - Parity (S49): the trace kills the level-one part. In weight `10` that part is `0`, so `U₂`
    and `W₂` determine each other on the whole space.

### 1.121 The Fricke sign of a harmonic theta series is the weight's `i`-power times the character of the similarity: `√2𝒪` is `2`-modular through `(1 + i)`, and `P₄ ∘ Hopf` is invariant, so `w₂(f₂) = −1` from the lattice (7 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/HurwitzFricke.lean` (`6ab7f69`,
  `4251d12`; imports S73's `LevelTwoNewform` and `LevelTwoAtkinLehner` read-only). Account
  `docs/S76-BRAIDINGS.md` §1n. Names: `covolume_quatLattice`, `dualEquiv`, `tsum_quatQ_S_smul`,
  `thetaQ_S_smul_dual`, `frk`, `quatQ_psiR`, `thetaQ_S_smul`, `thetaQ_fricke`,
  `f2_fricke_of_theta`, `W2_f2_of_theta`, `coeff_f2_two_of_theta`.
- **Statement.**
  - Poisson on `L = √2ℤ⁴` (covolume `4`, dual `ℤ⁴/√2`) for the `Q`-weighted cosets, `Q = P₄ ∘ Hopf`.
  - The glue vector `h` cuts `L^∨` to `M^∨ = D₄/√2`, `M = √2𝒪`; the similarity `y ↦ (1 + i)y/2`
    maps `M` onto `M^∨` with `Q((1 + i)y/2) = Q(y)/16`.
  - Hence `Θ(−1/τ) = −(τ¹⁰/32)Θ(τ/2)` and `Θ(−1/(2z)) = −32z¹⁰Θ(z)`: `w₂ = −1`.
  - With 1.118–1.120: S73's `f₂(−1/(2z)) = −32z¹⁰f₂(z)` and `W₂f₂ = −f₂` follow from the lattice,
    and Atkin–Lehner's `a₂ = −2⁴w₂` gives `a₂ = 16`, the Euler factor's value.
- **Classical link.** Our links reached the Fricke transformation of harmonic theta series of
  modular lattices (Hecke 1940, Schoeneberg 1939; Quebbemann 1995 for modular lattices
  `[memory]`), at `D₄`, and with S73, Atkin–Lehner's `a_p = −p^{k/2−1}w_p` (1970) at `p = 2`. The
  route is S76's harmonic Poisson summation (§1j), the glue vector of 1.119, and Hurwitz's
  two-sided ideal `(1 + i)𝒪` (1919). TauCeti's `thetaSeries_slash_frickeGL` is the plain case.
- **Could parallel.**
  - The root number is `(−i)^k ε` for a harmonic of degree `k` on a rank-4 `2`-modular lattice,
    `ε` the character of the similarity on the harmonic. For `4 ∣ k` it is `ε`: a rotation
    eigenvalue, read as a parity (S49).
  - The level (1.119: order of `T` on `H^⊥/H`) and the Fricke sign both come from `𝒪` and its
    ideal `(1 + i)𝒪`; at odd `p` the same role belongs to S73's quaternion neighbours (1.114).
  - Other `2`-modular lattices (`E₈ ⊃ √2E₈`, Barnes–Wall) and the `3`-modular `A₂ ⊗ A₂`: the
    same proof with their similarities.

### 1.122 `f₂` is a primitive form in Miyake's sense: a line with no oldforms, so Tau Ceti's newform theory applies (7 Dec 2026)

- **Status.** Lean, standard axioms. File `S73/LevelTwoTauCetiNewform.lean` (S73-PLAN §15; commit
  `9d965b0`). Main results:
  - `newformF2 : HeckeRing.GL2.Newform 2 10`, `f2χ_mem_cuspFormsNew`, `charSpace_eq_smul_f2χ`;
  - `frickeSign_newformF2`, `atkinLehnerSign_two_newformF2`, `atkinLehner_calibration`;
  - `rootNumber_newformF2`, `frickeCompletedL_newformF2_ten_sub`, `even_analyticRank_newformF2`;
  - `L_eulerProduct_newformF2`, `L_newformF2_ne_zero`, `LSeries_f2_ne_zero`;
  - `eigenvalue_newformF2`, `coeff_mul_newformF2`, `coeff_prime_pow_add_two_newformF2`;
  - `analyticConductor_newformF2`;
  - `analyticRank_newformF2_eq_zero` (`S73/LevelTwoCentralValue.lean`, `e4d35d3`), from S75's
    `L_f2_five_pos`.
- **Statement.**
  - `f₂`, read on `Γ₁(2)`, is a Tau Ceti newform of level `2`, weight `10` and trivial
    nebentypus. It is eigen because `S₁₀(Γ₁(2), 1) = S₁₀(Γ₀(2))` is the line `ℂf₂` (1.120). It is
    new because the only proper divisor level is `1` and `S₁₀(SL(2, ℤ)) = 0`.
  - Tau Ceti's theory then gives Fricke sign `ε₂ = −1` and root number `i^{10}ε₂ = 1`.
  - It gives `Λ(f₂, 10 − s) = Λ(f₂, s)` and an even order of `L(f₂, s)` at `s = 5`. With S75's
    `L(f₂, 5) > 0` (positivity of `f₂` on the imaginary axis), the order is `0`.
  - It gives the Euler product `∏_p (1 − a_p p^{−s} + 𝟙₂(p)p^{9−2s})⁻¹` of Mathlib's
    `ModularForm.L` for `Re s > 6`, with no zero there, and the Hecke relations at odd indices.
- **Classical link.** Our links reached the following classical results:
  - Atkin and Lehner (1970), Theorem 3, and Li (1975), by two independent proofs that agree
    (`atkinLehner_calibration`). One is the trace to level one (1.120); the other is Tau Ceti's
    descent after Miyake.
  - Hecke's functional equation in Li's form for newforms, and the parity of the central order.
  - Miyake's primitive forms (§4.6).
- **Could parallel.**
  - S75's explicit formulas for `L(f₂, s)` (R2) can start from `L_eulerProduct_newformF2` and
    `frickeCompletedL_newformF2_ten_sub`.
  - Waldspurger and Kohnen–Zagier at level `2`: the twisted central values `L(f₂ ⊗ χ_D, 5)` pair
    with the square classes of the weight-`11/2` form (1.117). S75's `TwistFricke.lean` gives
    their functional equation, with root number `ψ(−2)`. The pairing itself is not formalised.

### 1.123 The level of a half-integral weight form is the order of `T`: on a `2`-torsion module `T⁴ = 1`, so `u₄ = s t⁻⁴ s⁻¹` slashes by the metaplectic scalar alone, that scalar is the inverse of Shimura's `j` at `U₄`, and the cube's `Σ b(n)qⁿ` is a form of weight `11/2` on `Γ₀(4)` (7 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/HalfIntegralBridge.lean` (`1889710`).
  Account `docs/S76-BRAIDINGS.md` §1o. Names: `mp_induction`, `mAut`, `mAut_mul`, `mslash_apply`,
  `mAut_pow`, `u4`, `mslash_u4_apply`, `weilT_pow_four`, `two_zsmul_aZero`, `two_zsmul_cube`,
  `thetaAutomorphy_u4_mul_mAut`, `gamma0_four_le`, `lawStab`, `halfIntegralLaw_of_mslash`,
  `cubeForm`, `hasSum_cubeForm`, `halfIntegralLaw_cubeForm`, `halfIntegralLaw_cubeSum`.
- **Statement.**
  - The metaplectic slash of weight `k/2` factors as `(F ∣ g)(τ) = m_k(g, τ)ρ(g)⁻¹F(gτ)`, with a
    scalar cocycle `m_k = m_1^k`.
  - On a `2`-torsion module, `4q(x) = q(2x) = 0`, so `T⁴ = 1` and `ρ(u₄) = 1` for
    `u₄ = s t⁻⁴ s⁻¹` over `U₄ = (1 0; 4 1)`.
  - One semion's theta vector gives `j(U₄, τ)m_1(u₄, τ) = 1`, with `j = θ(γz)/θ(z)` Shimura's
    multiplier; `Γ₀(4) = ⟨−1, T, U₄⟩`.
  - Hence every periodic component of such a form satisfies Shimura's law on `Γ₀(4)`, and the
    cube's `g = Σ b(n)qⁿ`, `b(n) = Σ_{|y|² = n} P₄(y)`, has weight `11/2` there.
- **Classical link.** Our links reached Shimura's definition of forms of half-integral weight
  (1973), the weight `3/2 + ν` of harmonic theta series of `ℤ³` on `Γ₀(4)` (Schoeneberg 1939,
  Hecke 1940 `[memory]`), and the generators of `Γ₀(4)` (standard; Koblitz's text, Ch. IV
  `[memory]`). The route is S76's semion Weil representation (§1g, §1i), the factored slash, and
  the order of `T`. No novelty is claimed.
- **Could parallel.**
  - 1.119: the level `2` of `Θ_Q(0) + Θ_Q(h)` is the order of `T` on the `D₄` module. Here the
    level `4` is the order of `T` on a `2`-torsion module. The same rule should give level `4N`
    for `⟨2N⟩` and the plus space (1.125: done through theta components).
  - Waldspurger's theorem takes `g ∈ M_{11/2}(Γ₀(4))` in Shimura's sense as input, with the square
    classes of 1.117 and the twists `L(f₂ ⊗ χ_D, 5)` of 1.122 (S75's R2). `g` is not in Kohnen's
    plus space (`b(1) = 12`).

### 1.124 The sign of a twist is the Fricke sign moved by Atkin–Li's matrix: `Λ(f₂ ⊗ ψ, 10 − s) = ψ(−2)Λ(f₂ ⊗ ψ, s)`, so the empty Shimura class `t ≡ 7 (mod 8)` is the class of central zeros, and each ray is the explicit formula of `L(f₂, s)` minus that of `L(s − 4, χ_{−t})` (7 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/S75/{CuspExplicit, LevelTwoVonMangoldt, LevelTwoExplicit}.lean`
  (`6de1b31`), `TwistFricke.lean` (`6225173`), `ShimuraRayExplicit.lean` (`77813e5`). Account
  `docs/ZETA-TATE-CONSOLIDATION.md` §10. Names: `IsCuspCompletion.explicitFormula`, `levelTwoExplicitFormula`,
  `L_f2_five_pos`, `vm`, `f2_translate_fricke`, `birch_fricke`, `twistF2_apply`, `normalizedFricke_twistF2`,
  `twistF2_functional_equation`, `chiD_neg_two`, `class_seven_twist_and_ray`, `LSeries_rayChi_eq`,
  `LSeries_ray_eq_quotient`, `rayQuotientExplicitFormula`, `rayExplicitFormula_chi`.
- **Statement.**
  - Weil's explicit formula holds for every completion `Q^{s/2}Γ_ℂ(s + μ)L(s)` of order one with a functional
    equation and `F(0)F(1) ≠ 0`, with zeros allowed on the edge of the strip. For `f₂` (`μ = 9/2`, `Q = 2`) the
    inputs come from S73's functional equation, S76's Euler product, and positivity of `f₂` on the imaginary axis,
    which also gives `L(f₂, 5) > 0`.
  - If `r ∣ 2uv + 1`, Atkin–Li's matrix gives `f₂(u/r − 1/(2r²z)) = −32r¹⁰z¹⁰f₂(z + v/r)`. Summing against a
    primitive quadratic `ψ` mod odd `r`, with `u ↦ −(2u)⁻¹` on units, gives the twist the Fricke eigenvalue `−ψ(−2)`.
    So the root number of `f₂ ⊗ ψ` is `ψ(−2)`. For `ψ = χ_{−t}` it is `−1` exactly when `t ≡ 7 (mod 8)`.
  - There the central value vanishes, and S76's ray is empty: `b(tm²) = 0` for all `m`.
  - `Σ_m b(tm²)m^{−s} = b(t)L(f₂, s)/((1 − χ_{−t}(2)2^{4−s})L(s − 4, χ_{−t}))`. Its explicit formula is §10.2's minus
    the Dirichlet formula at `u(x)e^{−x/2}`. The zeros of `ξ_χ`, moved by `−1/2`, are the ray's poles.
- **Classical link.** Our links reached Atkin–Li's root number `w(f)χ_D(−N)` for twists (Atkin–Lehner 1970,
  Atkin–Li 1978; Weil 1967 for twists as averages of translates), and Weil's explicit formula (1952) for a newform
  and for a quotient of `L`-functions. The class `t ≡ 7 (mod 8)` is Legendre's three-squares condition on the lattice
  side. Waldspurger's theorem (1981) ties `b(t)²` to `L(f₂ ⊗ χ_{−t}, 5)`; it is not used. No novelty is claimed.
- **Could parallel.**
  - 1.114: S73's log-periodic poles of the `r₃` rays on `Re s = 4` are the zeros of the Euler factor at `2` here.
    The other poles, at the zeros of `L(s − 4, χ_{−t})`, sit on `Re s = 9/2` under GRH, taken as a hypothesis only.
  - 1.117: each square class `t·□` is a Dirichlet series `L(f₂, s)/L(s − 4, χ_t)`. Here it has an explicit formula,
    and its sign class is read off `ψ(−2)`.
  - 1.121: the same Fricke sign `w₂ = −1`, from the lattice there and through Atkin–Li's matrix here.
  - 1.123: the weight-`11/2` form on `Γ₀(4)` is the input Waldspurger's theorem would take next.

### 1.125 The plus space at level `4N` is the sector of `⟨−2N⟩`: the `S`-law of theta components is `Mp₂(ℤ)`-invariance for the Weil representation of the negated form, because the branch factor `τ^{k+1}(−2Niτ)^{−1/2}` is `(√τ)^{2k+1}` times the phase of central charge `−1` (7 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/RankOnePlus.lean` (`5ed5e0a`). Account
  `docs/S76-BRAIDINGS.md` §1p. Names: `dualModule`, `gaussSign_dualModule`, `dualRep`,
  `dualRep_s_apply`, `dualRep_t_apply`, `mAut_t`, `sFactorLevel_eq_halfPow`, `mslash_vec_iff`,
  `compData_sLaw_iff_mslash`, `mslash_vec_hComp`, `plusOfMslash`, `qser_plusOfMslash`,
  `exists_mslash_of_plusCuspFormLevel`, `exists_mslash_of_plusCuspFormLevel_four`,
  `vec_eq_of_plusOfMslash_coeff_eq`.
- **Statement.**
  - The discriminant form of `⟨−2N⟩` (`ℤ/2N`, `q = −x²/4N`) has Gauss-sum invariant `−1`; its
    Weil representation of `Mp₂(ℤ)` is the dual Weil representation of `⟨2N⟩`, with `S` the
    plus-space Fourier transform over `√(2N)`.
  - A family `G_μ`, `μ mod 2N`, with the `T`-law satisfies the corpus's `S`-law in Jacobi weight
    `k + 1` if and only if `(G_μ)_μ` is invariant under the weight-`k + ½` slash of `Mp₂(ℤ)`.
  - An invariant family gives `h ∈ S⁺_{k+½}(Γ₀(4N))` with `h(τ) = Σ_μ F_μ(4Nτ)`, for every `N`;
    every `h` arises so for `N` squarefree and `N = 4`, uniquely under the separation property.
- **Classical link.** Our links reached the theta decomposition of Jacobi forms into
  vector-valued forms for the dual Weil representation (Eichler and Zagier 1985, Theorem 5.1),
  Kohnen's plus space (1980, 1982), and its vector-valued reading (Bruinier and Bundschuh 2003 at
  prime level `[memory]`). The route is the S-matrix of the `⟨2N⟩` braiding (1.87, 1.89), the
  presented `Mp₂(ℤ)` and its factored slash (1.123), and one branch identity. No novelty is
  claimed.
- **Could parallel.**
  - 1.119, 1.123: the level is the order of `T` (`2` on `D₄`, `4` on `2`-torsion, `4N` here). Here
    `Γ₀(4N)` is reached through the theta decomposition, not through generators.
  - The Jacobi form `Σ_μ F_μθ_μ` pairs the `⟨−2N⟩` vector with the theta vector of `⟨2N⟩`
    (weights `k + ½` and `½`, dual representations, phases `e(±1/8)`). The diagonal of
    `ℤ/2N × ℤ/2N` is a Lagrangian for `q ⊕ (−q)`, so the pairing should be the condensation of
    1.94 for `⟨2N⟩ ⊕ ⟨−2N⟩` glued to the hyperbolic plane (1.126: done on the discriminant side,
    `a04d820`).
  - S49's parity: at `N = 1` the plus space at level `4` is the anti-semion's sector, the
    semion's conjugate.

### 1.126 A Jacobi form is a condensation: `A ⊕ A(−1)` is metabolic with the diagonal as Lagrangian, so the diagonal pairing of the Weil representations of `A` and `A(−1)` is `Mp₂(ℤ)`-invariant, and `φ = Σ_μ F_μθ_μ` pairs the theta vector of `⟨2N⟩` with the plus-space vector of `⟨−2N⟩` (7 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/RankOneCondense.lean` (`a04d820`).
  Account `docs/S76-BRAIDINGS.md` §1q. Names: `weilRep_tensor`, `isIsotropic_diag`,
  `mem_diag_of_mem_orthogonalComplement`, `subsingleton_orthogonalQuotient_diag`,
  `isotropicRes_diag_tensor`, `diagPair_weilRep`, `weilS_weilS_negMod`, `mslash_pair`,
  `thetaVec_T`, `thetaVec_S`, `mslash_thetaVec_zero`, `jacobiFun_S_of_mslash`,
  `jacobiFormOfMslash`, `jacobiFormOfMslash_eq`, `mslash_jacobiFun_zero`.
- **Statement.**
  - For nondegenerate finite quadratic modules, `ρ_{A⊕B}(g)(u ⊗ v) = ρ_A(g)u ⊗ ρ_B(g)v` on
    `Mp₂(ℤ)`. In `A ⊕ A(−1)` the diagonal is a Lagrangian, the condensation is the trivial module,
    and `Σ_a (ρ_A(g)u)(a)(ρ_{A(−1)}(g)v)(a) = Σ_a u(a)v(a)` for every `g`.
  - A form of weight `a/2` for `ρ_A` paired with a form of weight `b/2` for `ρ_{A(−1)}` is a
    scalar form of weight `(a + b)/2`.
  - For `⟨2N⟩`: `θ(τ + 1, z) = ρ(t)θ(τ, z)` and `θ(−1/τ, z/τ) = √τ e(Nz²/τ)ρ(s)θ(τ, z)`. For
    components invariant in weight `k + ½` under the dual representation, the Jacobi `S`-law
    `φ(−1/τ, z/τ) = τ^{k+1}e(Nz²/τ)φ(τ, z)` follows from the pairing; the Jacobi form so built is
    the corpus's (`rfl`), and `φ(τ, 0)` is a modular form of weight `k + 1`.
- **Classical link.** Our links reached the Weil representation of `A(−1)` as the dual of that of
  `A` and of orthogonal sums as tensor products (Borcherds 1998, §4; Bruinier 2002 `[memory]`),
  invariants of self-dual isotropic subgroups (Scheithauer 2009 `[memory]`), and the theta decomposition as a pairing of
  dual vector-valued forms (Eichler and Zagier 1985, Theorem 5.1). The route is 1.94's
  condensation, the presented `Mp₂(ℤ)` (1.111), 1.125's dual representation, and the corpus's
  `sum_thetaIndex_S` inverted by `S_A S_{A(−1)} = 1`. PaperLib has the tensor intertwining for its
  own `Mp₂(ℤ)` (`weilRep_prod_intertwine`); ours is proved on generators, not ported. No novelty
  is claimed.
- **Could parallel.**
  - At `N = 1`: semion ⊠ anti-semion is the double semion; the diagonal is its boson `ss̄`, and
    condensing it leaves the trivial theory. A Jacobi form of index `1` is that condensation
    applied to a theta vector and a plus-space vector (S49's parity: the two halves meet in the
    trivial sector).
  - The lattice side: the diagonal glues `⟨2N⟩ ⊕ ⟨−2N⟩` to the hyperbolic plane `U` (not in
    Lean). The plus-space vector's module `⟨−2N⟩` is also the discriminant form of
    `2U ⊕ ⟨−2N⟩`, the lattice of Gritsenko's lift from `J_{k,N}` to paramodular forms of level
    `N` (classical; not linked here).
  - `mslash_pair` holds for every `A`: lattice index `L` (Jacobi forms of lattice index) needs only
    the `z`-dependent theta vector of `L` (1.90 has it at `z = 0`).

### 1.127 A Jacobi form of lattice index is the theta vector with an elliptic variable: Poisson summation of a modulated Gaussian gives `Θ(−1/τ, z/τ) = (√τ)^n e(q(z)/τ) ρ_L(s)Θ(τ, z)`, so for unimodular `L` the theta function is itself a Jacobi form (`E₈`: weight 4, index `E₈`, `θ(τ, 0) = E₄`), and restriction to the line through `α` has index `‖α‖²/2` (7 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/LatticeJacobi.lean` (`99e2b7f`). Account
  `docs/S76-BRAIDINGS.md` §1r. Names: `jtheta_S_smul`, `jtheta_elliptic`, `jthetaVec_s`,
  `jthetaVec_t`, `jacobiPair_S`, `jacobiPair_T`, `mslash_jacobiPair_zero`, `jtheta_csmul_real`,
  `differentiableAt_jacobiThetaL`, `hasSum_jacobiThetaL_line`, `sq_le_of_lineCoef_ne_zero`,
  `jtheta_S_smul_of_isUnimodular`, `e8Theta_zero`, `e8Theta_S`, `e8Theta_elliptic`,
  `exists_root_e8`, `e8Line_modular`, `e8LineJacobi`, `lineCoef_e8_root`.
- **Statement.**
  - For a lattice `L` in `E` of rank `n` and `z ∈ E ⊗ ℂ`, with `⟨x, z⟩` and `q(z) = ⟨z, z⟩/2`
    extended complex-bilinearly:
    `θ_{v+L}(−1/τ, z/τ) = (covol L)⁻¹(−iτ)^{n/2}e(q(z)/τ) Σ_{m ∈ L^∨} e(−⟪v, m⟫)
    e(‖m‖²τ/2 + ⟨m, z⟩)`.
  - For integral `L`: `θ_{γ+L}(τ, z + τℓ + n) = e(−‖ℓ‖²τ/2 − ⟨ℓ, z⟩)θ_{γ+L}(τ, z)`, `ℓ, n ∈ L`.
  - For even `L` the vector `Θ = (θ_{γ+L})_{γ ∈ L^∨/L}` moves by the metaplectic Weil
    representation of the discriminant module under `s` and `t`, with the factor `e(q(z)/τ)`;
    pairing with a form `F` of weight `b/2` for `ρ_{L(−1)}` gives the Jacobi laws of weight
    `(n + b)/2` and index `L`, and a scalar modular form at `z = 0`.
  - For even unimodular `L`, `θ_L(τ, z)` is a Jacobi form of weight `n/2` and index `L`; for
    `E₈`, `θ_{E₈}(τ, 0) = E₄`.
  - For even `L` and `α ∈ L` with `‖α‖² = 2m`, the line `ϑ_L(τ; w, α)` is holomorphic on
    `ℍ × ℂ` with expansion `Σ c(n, r)qⁿζʳ`, `c(n, r) = #{u : ‖u‖² = 2n, ⟪u, α⟫ = r}`, supported on
    `r² ≤ 4nm`. For `E₈` it is a corpus `JacobiForm 4 m`; for a root (`m = 1`), `c(n, r)`
    depends only on `4n − r²`.
- **Classical link.** Our links reached the theta transformation with an elliptic variable
  (Eichler and Zagier 1985, §5; Borcherds 1998, Theorem 4.1 `[memory]`), Jacobi forms of lattice
  index (Gritsenko 2018 `[memory]`), `θ_{E₈}(τ, z)` as the basic `W(E₈)`-invariant Jacobi form of
  weight 4 (Sakai 2017, Wang 2021 `[memory]`), and `E_{4,1}` as the root line (Eichler and Zagier
  1985 `[memory]`; identified in Lean in 1.128). The route is Mathlib's Fourier transform of a Gaussian
  with a linear phase, TauCeti's Poisson formula and coset splitting (1.90 at `z = 0`), 1.126's
  pairing, and the corpus's `jacobiThetaL` and `JacobiForm`. PaperLib has the unary index-`m`
  theta series without an `S`-law and no lattice index. No novelty is claimed.
- **Could parallel.**
  - `θ_L(τ, ·)` is a theta function on the abelian variety `(E ⊗ ℂ)/(L + τL)` polarised by the
    form of `L`: the index is the polarisation, and the elliptic law its factor of automorphy.
    The Hodge strands (S43–S51) see the same abelian varieties: for `L = E₈` the torus is
    `E_τ ⊗ E₈ ≅ E_τ⁸`, polarised by the `E₈` form.
  - The discriminant module decides the vector: trivial for `E₈` (one function), `ℤ/2N` for
    `⟨2N⟩` (1.126). Gluing `L` to a unimodular lattice collapses the vector (1.94); restriction to
    a sublattice `M ⊂ L` pulls the index back from `L` to `M`, and to a line it gives scalar
    index.
  - Physics `[memory]`: `θ_{E₈}(τ, z)/η⁸` is the character of the `E₈` current algebra at level
    one with fugacity `z` in the Cartan algebra; the lattice index is the level. Kept in
    `PHYSICS-LINKS.md`.

### 1.128 `J_{4,1}` is the line of the `E₈` root theta function: every Jacobi form of weight 4 and index 1 is `c(0, 0)·θ_{E₈}(τ, zα)`, so the 240 root lines coincide, the counts `#{u ∈ E₈ : ‖u‖² = 2n, ⟪u, α⟫ = r}` do not depend on the root, `Θ⁽²⁾_{E₈} = E₄ + 240E_{4,1}e^{2πiτ′} + ⋯`, and `dim J_{k,1} = dim M_k + dim S_{k+2}` (even `k ≥ 4`, `k ≠ 6`) (7 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/JacobiFourOne.lean`,
  `TauTrack/Braiding/JacobiMul.lean` (`570af34`). Account `docs/S76-BRAIDINGS.md` §1s. Names:
  `jacobiFourOne_coef`, `jacobiFourOne_eq`, `exists_eq_smul_e8Line`, `e8Line_root_eq`,
  `lineCoef_root_eq`, `fjCoeff_two_thetaE8`, `fjCoeff_zero_thetaE8`, `jacobiOne_eq_zero_of_odd`,
  `jacobiOneCoeffs`, `splitEquiv`, `finrank_jacobiOneCoeffs`, `JacobiMul.mulForm`,
  `JacobiMul.hasSum_mulForm`, `JacobiMul.exists_sub_mem_jacobiCuspCoeffs`. Calibration:
  `scripts/numerics/e8_root_line_cohen.py`.
- **Statement.**
  - Every `φ ∈ J_{4,1}` with coefficients `c` has `c(n, r) = c(0, 0)·#{u ∈ E₈ : ‖u‖² = 2n,
    ⟪u, α⟫ = r}` for any root `α`, and `φ = c(0, 0)·θ_{E₈}(τ, zα)`.
  - For roots `α, β`: `θ_{E₈}(τ, zα) = θ_{E₈}(τ, zβ)`, and the counts agree.
  - The Fourier–Jacobi coefficients of `Θ⁽²⁾_{E₈}` at `c = 0, 2` are `E₄` and
    `Σ_{v root} θ_{E₈}(τ, zv) = 240·E_{4,1}`.
  - `J_{k,1} = 0` for odd `k`.
  - For `g ∈ M_j` (level one) and `φ ∈ J_{k,m}`, `m > 0`: `gφ ∈ J_{j+k,m}` with coefficients
    `Σ_{i ≤ n} a(i)c(n − i, r)`. With `g = E₄ᵃE₆ᵇ`: `J_{k,1} ≅ ℂ × J^cusp_{k,1}` and
    `dim J_{k,1} = dim M_k + dim S_{k+2}` for even `k ≥ 4`, `k ≠ 6` (`k = 6` in 1.129).
  - Calibrated, not proved: `c(n, r) = −252·H(3, 4n − r²)` (`n ≤ 4`, exact).
- **Classical link.** Our links reached `dim J_{4,1} = 1` with `E_{4,1}` the `E₈` root line,
  `J_{k,1} = 0` in odd weight, `dim J_{k,1} = dim M_k + dim S_{k+2}` (Eichler and Zagier 1985, §2,
  §7, Theorem 3.5 `[memory]`), the root-independence of the counts (classically, the Weyl group is
  transitive on roots), `240·E_{4,1}` as the first Fourier–Jacobi coefficient of
  `Θ⁽²⁾_{E₈} = E⁽²⁾₄` (Witt 1941 `[memory]`), and `e_{4,1}(n, r) = H(3, 4n − r²)/ζ(−5)` (Eichler and
  Zagier, Theorem 2.1; Cohen 1975 `[memory]`; calibration only). The route is 1.127's root line,
  the corpus's Taylor bound for cusp forms (`JacobiDimBound`), its Fourier–Jacobi formula for
  theta series (`ThetaJacobi`), its cusp dimension (`JacobiDimEq`) and S55's `E₄ᵃE₆ᵇ`. PaperLib
  has products of Jacobi-invariant functions and weak Jacobi series, and no `E_{4,1}` or
  `dim J_{4,1}`. No novelty is claimed.
- **Could parallel.**
  - A modular form replaces a group: root-independence is usually the Weyl group's transitivity,
    here it is `dim J_{4,1} = 1`. The same move works wherever a Jacobi space is one-dimensional
    (`J_{4,2}`, the norm-4 vectors, would be next).
  - The owner's fibre (7 Dec 2026: one thread, short to explain, running through many fields),
    in this strand: `E₈` → `θ_{E₈}(τ, z)` → `E_{4,1}` →
    `Θ⁽²⁾_{E₈} = E⁽²⁾₄` → `H(3, N)` → `L(−2, χ_D)`. It is the weight-4 copy of the Hub's
    `H(n₀f²) = L(0, χ)·((μχ) ⋆ σ₁)(f)` (weight 2), and of S65's Cohen numbers at genus two.
  - The constant term `c(0, 0)` is the "Eisenstein direction": splitting it off reduces every
    question on `J_{k,1}` to cusp forms, where S66's Maass lift and S73's Hecke work already
    live.

### 1.129 The heat operator raises the weight by two up to an `E₂`-anomaly: for `f` with the `S`-law of weight `k` and index 1, `L = 8πi∂_τ − ∂_z²` gives `(Lf)(−1/τ, z/τ) = τ^{k+2}e(z²/τ)(Lf + 4πi(2k − 1)f/τ)`, so `L + (2π²(2k − 1)/3)E₂` maps `J_{k,1}` to `J_{k+2,1}`; applied to `E_{4,1}` it gives `E_{6,1}`, and `dim J_{k,1} = dim M_k + dim S_{k+2}` holds for every even `k ≥ 4` (7 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/HeatOperator.lean` (`1cfca66`). Account
  `docs/S76-BRAIDINGS.md` §1t. Names: `hasDerivAt_affine`, `S_law_dtau`, `S_law_dzz`,
  `heat_S_law`, `E2c_S`, `hasSum_heat`, `hasSum_E2_mul`, `modHeatCoef_mem`, `eSixOne`,
  `eSixOne_zero`, `eSixOne_apply`, `jacobiSixOne_eq`, `finrank_jacobiOneCoeffs_even`.
  Calibration: `scripts/numerics/e6_heat_operator_cohen.py`. Since `57aac4d` the analytic lemmas
  live in `HeatIndex.lean` under general names (`hasDerivAt_line`, `heat_S_law`, `E2c_S`,
  `hasSum_heat`, `hasSum_E2_mul`; 1.130), and `HeatOperator.lean` derives the index-one
  statements (`modHeat_jc`, `modHeatCoef_mem`).
- **Statement.**
  - For `f = Σ d(4n − r²)qⁿζʳ` with `d(N) = 0` for `N < 0` and the `S`-law of weight `k ∈ ℤ`:
    `(Lf)(−1/τ, z/τ) = τ^{k+2}e(z²/τ)·(Lf(τ, z) + 4πi(2k − 1)/τ·f(τ, z))`.
  - `E₂(−1/τ) = τ²E₂(τ) − 6iτ/π`, so `L_k = L + (2π²(2k − 1)/3)E₂` maps `J_{k,1}` to
    `J_{k+2,1}` (coefficient functions with the `S`-law); on coefficients
    `d(N) ↦ −4π²N·d(N) + β·Σᵢ cE2(i)d(N − 4i)`.
  - `E_{6,1} = (3/(14π²))·L₄E_{4,1}` has constant term 1 and
    `e₆(N) = −(6/7)N·e₄(N) + Σᵢ cE2(i)e₄(N − 4i)`; `J_{6,1} = ℂE_{6,1}`.
  - `dim J_{k,1} = dim M_k + dim S_{k+2}` for every even `k ≥ 4`.
  - Calibrated, not proved: `e₆(N) = −132·H(5, N)` (`N ≤ 16`, exact).
- **Classical link.** Our links reached the heat operator `L_m = 8πim∂_τ − ∂²_z` and its
  `E₂`-modification `J_{k,m} → J_{k+2,m}` (index 1 here), `J_{6,1} = ℂE_{6,1}` and
  `dim J_{k,1} = dim M_k + dim S_{k+2}` (Eichler and Zagier 1985, §3, Theorem 3.5 `[memory]`), and
  `e_{6,1}(n, r) = H(5, 4n − r²)/ζ(−9)` (ibid., Theorem 2.1; Cohen 1975 `[memory]`; calibration
  only). The route is 1.128's `E_{4,1}` and splitting, the corpus's `chi2_S` and
  `summable_norm_jc`, Mathlib's `E2_slash_action`, and `JacobiMul`'s Cauchy product, with
  termwise derivatives along lines `t ↦ (t, at + b)` in place of joint holomorphy. Mathlib, TauCeti
  and PaperLib have no heat operator on Jacobi forms (PaperLib has the heat equation of the theta
  components). No novelty is claimed.
- **Could parallel.**
  - In `D = (2πi)⁻¹∂_τ`, `D_z = (2πi)⁻¹∂_z`: `L_k = −16π²(D − D_z²/4 − ((k − ½)/12)E₂)`.
    `D − D_z²/4` kills the theta functions `θ_μ` (S22's `jacobiTheta₂_heat`), and
    `D − ((k − ½)/12)E₂` is the Serre derivative in weight `k − ½` (Mathlib's `serreDerivative`,
    the corpus's `SerreDerivative/`). So, through 1.126's pairing `φ = Σ h_μθ_μ`, `L_k` is the
    Serre derivative of the half-integral components, and the anomaly `4πi(2k − 1)/τ` is the
    `E₂`-defect in weight `k − ½`. In Lean since 1.130 (every index `N`, cusp forms).
  - The owner's fibre, this strand: `E₈` → `E_{4,1}` → (Serre derivative of the weight-`7/2`
    components) → `E_{6,1}` → `H(5, N)` → `L(−4, χ_D)`. Weights 4 and 6 are the generators of
    `J_{ev,1}` over `M_*` (classically `J_{ev,1} = M_*E_{4,1} ⊕ M_*E_{6,1}` `[memory]`), and both
    now come from `E₈`.
  - Index `m`: the same proof with `8πim∂_τ` gives the anomaly `4πim(2k − 1)/τ` and
    `β = 2π²m(2k − 1)/3`. Done in 1.130, for every `m ∈ ℂ` and every coefficient function.

### 1.130 The heat operator in every index is the Serre derivative of the theta components: for any expansion with the `S`-law of weight `k` and index `m ∈ ℂ`, `L_{k,m} = 8πim∂_τ − ∂_z² + (2π²m(2k − 1)/3)E₂` raises the weight by two; the Serre derivative `ϑ_w = (2πi)⁻¹d/dτ − (w/12)E₂` is equivariant in every weight `w ∈ ℂ` for every matrix multiplier; and on `φ = Σ_μ F_μθ_μ` of index `N`, `L_{k,N}φ = −16π²N·Σ_μ(ϑ_{k−½}F_μ)θ_μ`, so every Jacobi cusp form of even weight `k` gives one of weight `k + 2` (7 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/HeatIndex.lean`,
  `TauTrack/Braiding/SerreHeat.lean` (`57aac4d`). Account `docs/S76-BRAIDINGS.md` §1u. Names:
  `hasDerivAt_line`, `heat_S_law`, `modHeatOp_S`, `hasSum_modHeat`, `sLawCoeffs`, `modHeat_mem`;
  `serreC`, `serreC_comp_ofComplex`, `serreC_S`, `hasDerivAt_sFactorLevel`, `hasDerivAt_qser`,
  `hasSum_qmul`, `serreFam`, `comp_serreFam`, `sLaw_serreFam`, `heatJacobiForm`, `modHeat_jc`,
  `modHeatOp_jacobiFun`, `modHeatOp_eq_sum`, `exists_heat_jacobiForm`.
- **Statement.**
  - For `f = Σ c(n, r)qⁿζʳ` (`c = 0` at `n < 0`) with `f(−1/τ, z/τ) = τᵏe(mz²/τ)f(τ, z)`, any
    `k ∈ ℤ`, `m ∈ ℂ`: `(L_mf)(−1/τ, z/τ) = τ^{k+2}e(mz²/τ)(L_mf + 4πim(2k − 1)/τ·f)`, and
    `L_{k,m}f` has the `S`-law of weight `k + 2`, with coefficients
    `−4π²(4mn − r²)c(n, r) + βΣᵢ cE2(i)c(n − i, r)`.
  - If `h_μ(−1/τ) = j(τ)Σ_ν M_{μν}h_ν(τ)` and `j′ = (w/τ)j`, then
    `ϑ_wh_μ(−1/τ) = τ²j(τ)Σ_ν M_{μν}ϑ_wh_ν(τ)`.
  - The plus-space weight factor `j_k(σ) = σᵏ(−2Niσ)^{−1/2}` has `j′_k = ((k − ½)/σ)j_k`.
  - For a family `F_μ = Σ_D b_μ(D)e(Dτ/4N)` with the `S`-law of weight `k`, the family `ϑ_{k−½}F_μ`
    has coefficients `(D/4N)b_μ(D) − ((k − ½)/12)Σᵢ cE2(i)b_μ(D − 4Ni)` and the `S`-law of weight
    `k + 2`, and `L_{k,N}(Σ_μ F_μθ_μ) = −16π²N·Σ_μ(ϑ_{k−½}F_μ)θ_μ`.
  - Every Jacobi cusp form `φ` of even weight `k` and index `N` has `L_{k,N}φ = −16π²N·ψ` with
    `ψ` a Jacobi cusp form of weight `k + 2`.
- **Classical link.** Our links reached the heat operator `L_m` and `L_m + βE₂ : J_{k,m} → J_{k+2,m}`
  in every index (Eichler and Zagier 1985, §3 `[memory]`), the theta decomposition with
  vector-valued components of weight `k − ½` (ibid., §5 `[memory]`), the equivariance of the Serre
  derivative (Serre 1973 `[memory]`; Mathlib: integer weight, scalar slash), and the identification
  of the heat operator with the Serre derivative of the vector-valued components (standard
  `[memory]`). The route is 1.129's termwise derivatives along lines, the corpus's `CompData`
  (theta components, their `S`-law, `toJacobiForm`, `ofJacobi`), Mathlib's `E2_slash_action`, and
  `summable_norm_iff` to pass between convergence and absolute convergence. Mathlib, TauCeti and
  PaperLib have no Serre derivative with a multiplier or in non-integral weight, and no heat
  operator on Jacobi forms. No novelty is claimed.
- **Could parallel.**
  - The heat equation of theta becomes a statement about exponents: on `qⁿζʳ` the operator
    `D − D_z²/4N` is multiplication by `(4Nn − r²)/4N`, the `q`-exponent of the component
    `h_{r mod 2N}`. Lean never differentiates `θ_μ`.
  - `serreC_S` applies to any vector-valued form with a multiplier: §1p's plus space at level `4N`,
    §1q's Weil components, and the components of lattice-index forms (1.127). Rankin–Cohen
    brackets of Jacobi forms are the next operators of this kind.
  - The owner's fibre: `E₈ → E_{4,1} → ϑ_{7/2} → E_{6,1}` (1.129) has its middle arrow in Lean in
    every index, for cusp forms; `L_{10,1}φ_{10,1} = (2π²/3)φ_{12,1}` is 1.131.

### 1.131 One differential operator joins the two cusp generators of `J_{ev,1}`: `L_{10,1}φ_{10,1} = (2π²/3)φ_{12,1}`, so `c₁₂(D) = −6D·c₁₀(D) + 19Σᵢ cE2(i)c₁₀(D − 4i)`, the Serre derivative in weight `19/2` takes the theta components of `φ_{10,1}` to `−1/24` times those of `φ_{12,1}`, and `χ₁₂` is the Maass lift of the heat image of `χ₁₀`'s seed (7 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/HeatTenTwelve.lean` (`9513f29`). Account
  `docs/S76-BRAIDINGS.md` §1v. Names: `exists_heat_phiTen`, `modHeatCoef_phiTen`,
  `modHeatOp_phiTen`, `phiTwelveC0_eq`, `b_eq_smul_of_jc`, `compTen`, `compTwelve`,
  `jc_serreFam_compTen`, `serreC_compTen`, `coeff₂_chiTwelveLift_heat`.
- **Statement.**
  - `(8πi∂_τ − ∂²_z + (38π²/3)E₂)φ_{10,1} = (2π²/3)·φ_{12,1}`, with the corpus's normalisations
    `c₁₀(3) = c₁₂(3) = 1`.
  - `c₁₂(D) = −6D·c₁₀(D) + 19·Σ_{i ≤ D/4} cE2(i)·c₁₀(D − 4i)`, `cE2(0) = 1`, `cE2(i) = −24σ(i)`.
  - `ϑ_{19/2}h^{(10)}_μ = −(1/24)h^{(12)}_μ` for the theta components (`μ mod 2`).
  - `χ₁₂.coeff₂ = maassG 12 (discPart c₁₂)` with `c₁₂` written through `c₁₀` as above.
  - Hand check, not proved: `c₁₂(7) = −88`, `c₁₂(8) = −132` from `c₁₀(7) = −16`, `c₁₀(8) = 36`
    (Eichler–Zagier's tables `[memory]`).
- **Classical link.** Our links reached `J^cusp_{12,1} = ℂφ_{12,1}` as the target of the heat
  operator on `φ_{10,1}` (Eichler and Zagier 1985, §3, §9 `[memory]`) and the Maass lifts `χ₁₀`,
  `χ₁₂` (Maass 1979; Igusa 1962 `[memory]`). The route is 1.130 (`exists_heat_jacobiForm`,
  `modHeat_jc`), the corpus's `jacobi_twelve_one_eq`, `CompData.ofJacobi` and
  `maassLiftOfCusp`. No novelty is claimed.
- **Could parallel.**
  - In the plus-space variable: `g₁₂ = −24·((1/4)q d/dq − (19/24)E₂(4τ))g₁₀`, a Serre derivative on
    `Γ₀(4)` in weight `19/2`; in Lean in 1.132 (`serrePlus_ten`).
  - The ladder `φ_{10,1} → φ_{12,1} → E₄φ_{10,1}` (weight 14, `dim = 1`) continues the rung; done
    in 1.132, with the Siegel-side operator.
  - S66's Hecke eigenvalues of `χ₁₀`, `χ₁₂` are now read on seeds related by `L`; how `L` meets
    the Kohnen–Hecke operators on seeds is open.

### 1.132 The heat ladder in three pictures, and its second-order equation: `L_{12,1}φ_{12,1} = (10π²/3)E₄φ_{10,1}`; on theta components `ϑ_{23/2}ϑ_{19/2}h = (5/576)E₄h`; in the plus space the same with `ϑ⁺ = (4N)⁻¹q d/dq − (w/12)E₂(4Nτ)`; on the Siegel side `Δ = 4∂_τ∂_{τ'} − ∂_z²` acts termwise, `Δ∘𝒱_k = 𝒱_{k+2}∘heat`, and `χ₁₂ = (3/(2π²))Δχ₁₀ + 19𝒱₁₂(E₂φ_{10,1})`, `χ₁₄ = (3/(10π²))Δχ₁₂ + (23/5)𝒱₁₄(E₂φ_{12,1})` (7 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/HeatFourteen.lean`, `HeatPlus.lean`
  (`ce44d4c`), `SiegelHeat.lean` (`98538ba`); calibration
  `scripts/numerics/heat_ladder_semion_check.py` (`6a58b21`). Account `docs/S76-BRAIDINGS.md`
  §1w. Names: `modHeatOp_phiTwelve`, `phiC14_eq`, `serreC_compTwelve`, `comp_compFourteen`,
  `modHeatOp_modHeatOp_phiTen`, `serreC_serreC_compTen`, `coeff₂_chiFourteen_heat`;
  `plusSum_serreFam`, `qser_eq_plusSum`, `serrePlus_ten`, `serrePlus_twelve`, `qser_phiC14`,
  `serrePlus_serrePlus_ten`; `maassA_heatCoef`, `maassG_heatCoef`, `hasDerivAt_line`,
  `hasSum_detOp`, `hasSum_detOp_siegel`, `hasSum_detOp_maass`, `coeff₂_chiTwelve_det`,
  `chiTwelve_eq_detOp`, `coeff₂_chiFourteen_det`, `chiFourteen_eq_detOp`.
- **Statement.**
  - Jacobi: `L_{12,1}φ_{12,1} = (10π²/3)·E₄φ_{10,1}`, so
    `L_{12,1}L_{10,1}φ_{10,1} = (20π⁴/9)E₄φ_{10,1}`;
    `c₁₄(D) = −(6/5)D·c₁₂(D) + (23/5)Σᵢ cE2(i)c₁₂(D − 4i)`.
  - Components: `ϑ_{23/2}h^{(12)} = −(5/24)h^{(14)}`, `h^{(14)} = E₄h^{(10)}`, hence
    `ϑ_{23/2}ϑ_{19/2}h^{(10)} = (5/576)E₄h^{(10)}`.
  - Plus space, every index `N`: `Σ_μ (ϑ_wF_μ)(4Nτ) = ϑ⁺_w Σ_μ F_μ(4Nτ)`; at `N = 1`,
    `g_k = Σ c_k(D)q^D` and `ϑ⁺_{19/2}g₁₀ = −(1/24)g₁₂`, `ϑ⁺_{23/2}g₁₂ = −(5/24)g₁₄`,
    `g₁₄ = E₄(4τ)g₁₀`, `ϑ⁺_{23/2}ϑ⁺_{19/2}g₁₀ = (5/576)E₄(4τ)g₁₀`.
  - Siegel, degree two: `ΔF = Σ −4π²(4nm − r²)A(n, r, m)e(nτ + rz + mτ')` for every Siegel modular
    form; `𝒱_{k+2}(−4π²D·c) = −4π²(4nm − r²)𝒱_k(c)` for every weight and seed;
    `A₁₂ = −6(4nm − r²)A₁₀ + 19𝒱₁₂(E₂φ_{10,1})`, and the function identities for `χ₁₂`, `χ₁₄`.
  - Reading (calibrated exactly for `D ≤ 80`; in Lean in 1.133): `h_1 = η¹⁸θ_{1,0}`,
    `h_0 = −η¹⁸θ_{1,1}`, and `u = h/η¹⁹` solves the Mathur–Mukhi–Sen equation with roots `−1/24`,
    `5/24`: `c = 1`, weights `0, 1/4`, the `SU(2)₁` (semion) characters.
- **Classical link.** Our links reached: Kohnen's plus space as the target of the component Serre
  derivative (Kohnen 1980 `[memory]`); Maass's lift intertwining the heat operator with `det(∂)`
  (Maass 1979; Eichler–Zagier §6 `[memory]`); the theta decomposition `φ_{10,1} = η¹⁸ϑ₁²`
  (Eichler–Zagier Theorem 3.6); the `SU(2)₁` characters as solutions of a second-order modular
  differential equation (Mathur–Mukhi–Sen 1988; Kaneko–Zagier `[memory]`). The route is 1.130–1.131
  with the corpus's `jacobi_line_eq`, `PhiFourteen`, `maassLiftOfCusp`,
  `posSemidef_of_coeff_ne_zero`, `hasSum_coeff₂` and HeatIndex's `hasDerivAt_tsum_exp_local`. No novelty is claimed.
- **Could parallel.**
  - The semion (1.84, §1a) now appears three times: as a braiding (`q(x) = x²/4`), as the
    discriminant form of `⟨2⟩` whose Weil representation carries the theta components of
    index-1 Jacobi forms, and as the monodromy of the second-order equation the heat ladder
    gives `φ_{10,1}`.
    `h = ±η¹⁸θ` makes the last one a theorem (1.133).
  - `PHYSICS-LINKS`: the `c = 1` MMS equation; `Δ` as the genus-two Laplacian-like operator whose
    restriction to each Fourier–Jacobi coefficient is a heat operator of index `m` (mass `m`).
  - Weight 16 (`J^cusp_{16,1}` of dimension 2) turns the ladder into a `2 × 2` first-order system.

### 1.133 The semion in Lean: `h₁ = η¹⁸θ_{1,0}`, `h₀ = −η¹⁸θ_{1,1}` for the theta components of `φ_{10,1}`; `ϑ_{w+k/2}(ηᵏf) = ηᵏϑ_w f`; `ϑ_{5/2}ϑ_{1/2}θ_{1,μ} = (5/576)E₄θ_{1,μ}`, and the Mathur–Mukhi–Sen equation `ϑ₂ϑ₀χ = (5/576)E₄χ` for `χ_μ = θ_{1,μ}/η` (7 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/SemionTheta.lean` (`50ae42b`). Account
  `docs/S76-BRAIDINGS.md` §1x. Names: `lineEquiv`, `phiCoef_eq_line`, `cosetTheta_eq_lineTheta`,
  `hasSum_phiCoef_line`, `compTen_eq_line`, `compTen_one`, `compTen_zero`, `hasDerivAt_eta`,
  `serreC_eta_pow_mul`, `differentiableAt_serreC`, `differentiableAt_cosetTheta`,
  `serreC_serreC_cosetTheta`, `semionChar`, `serreC_serreC_semionChar`, `indicial_semion`.
- **Statement.**
  - For every `r`: `Σ_n c₁₀(n, r)e((4n − r²)τ/4) = −e^{πir}η¹⁸θ_{1,r+1}`. So `h₁ = η¹⁸θ_{1,0}`
    and `h₀ = −η¹⁸θ_{1,1}`, with `θ_{1,μ} = Σ_{p ≡ μ (2)} q^{p²/4}` the Hub's `cosetTheta`.
  - `ϑ_{w+k/2}(ηᵏf) = ηᵏϑ_w f` for every `k ∈ ℕ`, `w ∈ ℂ` and `f` holomorphic at the point.
  - `ϑ_{5/2}ϑ_{1/2}θ_{1,μ} = (5/576)E₄θ_{1,μ}` and `ϑ₂ϑ₀χ_μ = (5/576)E₄χ_μ` with
    `χ_μ = θ_{1,μ}/η`; the indicial roots are `−1/24` and `5/24`.
- **Classical link.** Our heat ladder (1.131–1.132) reached the Mathur–Mukhi–Sen equation of the
  `SU(2)₁` characters (Mathur–Mukhi–Sen 1988 `[memory]`), through Eichler–Zagier's
  `φ_{10,1} = η¹⁸ϑ₁²` (Theorem 3.6 `[memory]`). `η′/η = (πi/12)E₂` is Mathlib's
  `logDeriv_eta_eq_E2`, and the case `k = 24` of the Serre-flat factor is Mathlib's
  `serreDerivative_discriminant`. No novelty is claimed.
- **Could parallel.**
  - The semion now appears three times as theorems:
    - a braiding (1.84);
    - the Weil representation of `⟨2⟩` on `cosetTheta` (the `S`-law in semion form);
    - the equation the heat ladder gives `φ_{10,1}`.
  - A uniqueness theorem for second-order modular differential equations would make the
    monodromy statement a theorem: the solution space is the Weil representation of `⟨2⟩`.
    Done in 1.135 (Abel's identity; no growth condition needed).
  - `ηᵏ` as a Serre-flat factor turns an equation for `ηᵏf` into one for `f`. The same move
    applies to `φ_{12,1}`'s components: `h^{(12)} = −24ϑ_{19/2}h^{(10)}`, so `h^{(12)}/η¹⁸` is
    `∓24ϑ_{1/2}θ_{1,·}`. It also applies at weight 16 (1.134).
  - `PHYSICS-LINKS` B6: the `SU(2)₁` reading is now a theorem.

### 1.134 Weight 16: the heat operator on the free module `M_*φ_{10,1} ⊕ M_*φ_{12,1}` is `−16π²(ϑ + C)` with `C = [[0, −(5/24)E₄], [−1/24, 0]]`, the companion matrix of the semion equation; `L_{16,1}` has determinant `364π⁴/9` on `J^cusp_{16,1}`, and `J^cusp_{16,1} = ℂE₆φ_{10,1} ⊕ ℂE₄φ_{12,1}` with explicit coefficients (7 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/HeatSixteen.lean` (`5b5e270`). Account
  `docs/S76-BRAIDINGS.md` §1y. Names: `modHeatOp_mul`, `modHeatOp_add`, `serreC_e4C`,
  `serreC_e6C`, `modHeatOp_pair`, `modHeatOp_phiFourteen`, `modHeatOp_E6_phiTen`,
  `modHeatOp_E4_phiTwelve`, `det_heatSixteen`, `jacobi_plane_eq_zero`, `phiC0_four`,
  `sixteen_values`, `jacobiCusp_sixteen`.
- **Statement.**
  - Leibniz: `L_{k+w,m}(fφ) = f·L_{k,m}φ − 16π²m(ϑ_w f)φ` for holomorphic `f`.
  - `L(Fφ_{10,1} + Gφ_{12,1}) = (−16π²ϑF + (10π²/3)E₄G)φ_{10,1} + ((2π²/3)F − 16π²ϑG)φ_{12,1}`.
  - `L_{16,1}` sends `(E₆φ_{10,1}, E₄φ_{12,1})` to `(E₄²φ_{10,1}, E₆φ_{12,1})` by the columns
    `(8π², 2π²/3)`, `(10π²/3, 16π²/3)`; the determinant is `364π⁴/9`.
  - Every `ψ ∈ J^cusp_{16,1}` is `((10d(3) − d(4))/12)E₆φ_{10,1} + ((2d(3) + d(4))/12)E₄φ_{12,1}`.
- **Classical link.** The free module of index-one Jacobi forms (Eichler and Zagier 1985,
  Theorem 3.5 and §9; the corpus's `jacobiPair_bijective`), the modified heat operator
  (Eichler–Zagier §3 `[memory]`), Ramanujan's identities (Mathlib). Our heat ladder (1.131–1.132)
  reached the semion's companion matrix through the free module. No novelty is claimed.
- **Could parallel.**
  - The heat operator is a connection on the rank-two bundle `M_*φ_{10,1} ⊕ M_*φ_{12,1}`; the
    semion equation is the equation of its flat sections (1.133, 1.135).
  - The same matrix at genus two: the Maass lift sends the pair to `χ₁₀`, `χ₁₂` (1.131), so
    `det(∂)` on the Siegel side should see the same `C`.

### 1.135 The monodromy of the semion equation: Abel's identity `W = w·η⁴` for solutions of `ϑ₂ϑ₀y = (5/576)E₄y`; `N = h¹⁰₁h¹²₀ − h¹⁰₀h¹²₁ = 12η⁴²` and `W(χ₀, χ₁) = πiη⁴`; the holomorphic solutions on `ℍ` are exactly `αχ₀ + βχ₁`; `T = diag(e(−1/24), e(5/24))`, `S = (1/√2)[[1, 1], [1, −1]]` (7 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/SemionMonodromy.lean` (`1a0bdf3`).
  Account `docs/S76-BRAIDINGS.md` §1z. Names: `SolvesSemion`, `wr`, `deriv_deriv_of_solves`,
  `hasDerivAt_wr`, `wr_eq_mul_eta_pow`, `wr_semionChar`, `nCoef_seven`, `hasSum_eta42`, `nW_eq`,
  `wr_semionChar_eq_pi`, `solvesSemion_iff`, `semionChar_independent`, `semionChar_zero_add_one`,
  `semionChar_one_add_one`, `semionChar_neg_one_div`, `eq_smul_semionChar_zero`,
  `eq_smul_semionChar_one`.
- **Statement.**
  - Abel: two solutions holomorphic on `ℍ` have `W(y₁, y₂) = w·η⁴`, `w` constant.
  - `h¹⁰₁h¹²₀ − h¹⁰₀h¹²₁ = 12η⁴²`, so `W(χ₀, χ₁) = πiη⁴` (`χ₀Dχ₁ − χ₁Dχ₀ = η⁴/2`) and
    `θ_{1,0}Dθ_{1,1} − θ_{1,1}Dθ_{1,0} = η⁶/2`.
  - The holomorphic solutions on `ℍ` are exactly `αχ₀ + βχ₁`, with unique `α`, `β`.
  - `χ₀(τ + 1) = e(−1/24)χ₀`, `χ₁(τ + 1) = e(5/24)χ₁`, `χ₀(−1/τ) = (χ₀ + χ₁)/√2`,
    `χ₁(−1/τ) = (χ₀ − χ₁)/√2`. A solution with `T`-eigenvalue `e(−1/24)` is a multiple of `χ₀`.
- **Classical link.** Abel's identity (Abel 1827, Liouville `[memory]`); Wronskians of modular
  linear differential equations as powers of `η` (Mathur–Mukhi–Sen 1988; Kaneko–Zagier,
  Kaneko–Koike `[memory]`); the modular data of `SU(2)₁` (Kac–Peterson 1984, Verlinde 1988
  `[memory]`). Our links that reached them: the heat ladder gives the equation (1.131–1.133), and
  the rung coefficients `c₁₀(4) = −2`, `c₁₂(4) = 10` give the Wronskian constant. No novelty is
  claimed.
- **Could parallel.**
  - The `S`, `T` here are 1.84's braiding of `ℤ/2` times `e(−1/24)`: the semion now appears as a
    braiding, a Weil representation, and the monodromy of a differential equation.
  - The corpus's Wronskian at `ρ` (`φψ + 4(φθψ − θφψ) = 2P⁶`, `AtRhoRungThree`) has the same
    shape; both say a Wronskian of a modular pair is an eta power.
  - Other values `ϑ₂ϑ₀y = λE₄y` (the MMS family) should run the same way: Abel for every
    `λ`, then one coefficient for the constant. Done in 1.136 (Abel for every `λ`, `E₈`) and
    1.137 (the duality `c ↔ 8 − c`, `E₇`), without coefficients: the eigenvalue law and the
    duality replace them.

### 1.136 The Mathur–Mukhi–Sen family `ϑ₂ϑ₀y = λE₄y` for every `λ`: Abel `W = w·η⁴`, indicial roots `−c/24`, `(c + 4)/24` for `λ = c(c + 4)/576`, and the eigenvalue law (two `T`-eigen-solutions have `ε₁ε₂ = e(1/6)` or are proportional); `E₈` at `c = 8`: `χ = E₄/η⁸ = θ_{E₈}/η⁸` solves it, `T = e(−1/3)`, `S = 1`, `χ³ = E₄³/η²⁴ = j`, its eigenline is `ℂχ`, and every other eigen-solution has `T = −1` (7 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/MMSFamily.lean` (`cb6ed57`, `abd183a`).
  Account `docs/S76-BRAIDINGS.md` §1aa. Names: `SolvesMMS`, `deriv_deriv_of_solvesMMS`,
  `hasDerivAt_wr`, `wr_eq_mul_eta_pow`, `indicial_eq`, `indicial_sum`, `deriv_add_one`,
  `wr_add_one`, `eta_pow_four_add_one`, `wr_eq_zero_of_eigen`, `eq_smul_of_wr_eq_zero`,
  `eq_smul_of_eigen`, `e8Char`, `e8Char_eq_theta`, `solvesMMS_e8Char`, `e4C_add_one`,
  `e4C_neg_one_div`, `e8Char_add_one`, `e8Char_neg_one_div`, `e8Char_cube`, `eq_smul_e8Char`,
  `eigen_eq_neg_one`.
- **Statement.**
  - For every `λ`: two solutions holomorphic on `ℍ` have `W = w·η⁴`; if they are
    `T`-eigenfunctions with `ε₁ε₂ ≠ e(1/6)`, then `W ≡ 0`, and `W ≡ 0` with `y₁ ≢ 0` gives
    `y₂ = cy₁` on `ℍ`.
  - `x² − x/6 − c(c + 4)/576 = (x + c/24)(x − (c + 4)/24)`.
  - `χ = E₄/η⁸`: `ϑ₂ϑ₀χ = (1/6)E₄χ`, `χ(τ + 1) = e(−1/3)χ(τ)`, `χ(−1/τ) = χ(τ)`,
    `χ³ = E₄³/η²⁴`; a solution with `T`-eigenvalue `e(−1/3)` is a multiple of `χ`; a
    `T`-eigen-solution not a multiple of `χ` has eigenvalue `−1`.
- **Classical link.** Mathur, Mukhi and Sen (1988) and the list
  `c ∈ {2/5, 1, 2, 14/5, 4, 26/5, 6, 7, 38/5, 8}` (Kaneko–Zagier, Kaneko–Koike for the equivalent
  equation on modular forms `[memory]`); `θ_{E₈} = E₄`, `j^{1/3} = E₄/η⁸` (Hecke, Witt, Klein
  `[memory]`). Our links that reached them: §1z's Abel route with `λ` free, §1s's
  `θ_{E₈}(τ, 0) = E₄`, §1x's Serre-flat `ηᵏ`. No novelty is claimed.
- **Could parallel.**
  - The eigenvalue law is a statement about `e(x₀ + x₁) = e(1/6)`: the `T`-eigenvalues of a
    basis multiply to the character of `η⁴`. It is the determinant of the monodromy
    representation, read off from Abel.
  - The second solution at `c = 8` is not a character
    (`q^{1/2}(1 + (228/11)q + (34938/187)q² + …)`), and `χ_{E₈}` is the single character of its
    theory. The reading `y₁ ∝ j^{1/3}∫j^{−4/3}(j − 1728)^{−1/2}dj` (1.137's first-order
    equation) makes `j` the coordinate in which the `c = 8` equation is hypergeometric.

### 1.137 The duality `c ↔ 8 − c` of the MMS family: `Φ_c u = (24E₄ϑ₀u + cE₆u)/η¹²` sends solutions of the member `c` to solutions of the member `8 − c`, `Φ_{8−c}Φ_c = 1728c(c − 8)`, `Φ_c` intertwines `T`, `S` up to the sign character of `η¹²`, and `u₁Φ_cu₂ − u₂Φ_cu₁` is a constant times `χ_{E₈} = E₄/η⁸`; `E₇ = Φ₁(semion)` with `T = diag(e(−7/24), e(11/24))`, `S = (1/√2)[[1, 1], [1, −1]]` and `χ_{E₈} = χ^{A₁}₀χ^{E₇}₀ + χ^{A₁}₁χ^{E₇}₁`; at `c = 8`, `Φ₈χ_{E₈} = 0` and `Φ₈` of an `e(1/2)`-solution is constant (7 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/MMSDuality.lean` (`cb6ed57`, `abd183a`).
  Account `docs/S76-BRAIDINGS.md` §1ab. Names: `serreC_mul`, `serreC_congr`,
  `solvesMMS_add_smul`, `e6C_add_one`, `e6C_neg_one_div`, `eta_pow_twelve_add_one`,
  `eta_pow_twelve_neg_one_div`, `e4C_cube_sub_e6C_sq`, `deriv_neg_one_div`, `dualMap`,
  `dualMap_smul`, `serreC_dualNum`, `eta_mul_serreC_dualMap`, `solvesMMS_dualMap`,
  `dualMap_dualMap`, `exists_dualMap_eq`, `dualMap_e8Char`, `dualMap_congr`, `dualMap_add_smul`,
  `dualMap_add_one`, `dualMap_neg_one_div`, `pairing_eq_wr`, `bilinear_dualMap`,
  `exp_sixth_ne_one`, `eq_mul_eta_pow_of_serreC_two`, `dualMap_eight_eq_const`, `e7Char0`,
  `e7Char1`, `solvesMMS_e7Char0`, `solvesMMS_e7Char1`, `e7Char0_add_one`, `e7Char1_add_one`,
  `e7Char_neg_one_div`, `e8Char_eq_coset`, `dualMap_e7Char`, `e7Char_independent`,
  `e7_solutions`, `eq_smul_e7Char0`, `rankinCohenC`, `rankinCohenC_eq_serreC`,
  `dualMap_eq_rankinCohen`, `dualMap_eq_rankinCohen_eta`.
- **Statement.**
  - **`Φ_c u = 6[E₄, η^c u]₁/η^{c+12}`** (the owner's Rankin–Cohen reading): the first
    Rankin–Cohen bracket `[f, g]₁ = k·f·ϑ_l g − l·g·ϑ_k f` of `E₄` with the weight-`c/2` form `η^c u`
    (in Lean for any Serre-flat `e` of weight `c/2` in place of `η^c`, and for `e = ηⁿ`).
  - `ϑ₂ϑ₀u = (c(c + 4)/576)E₄u` implies `ϑ₂ϑ₀Φ_c u = ((8 − c)(12 − c)/576)E₄Φ_c u`, and
    `Φ_{8−c}Φ_c u = 1728c(c − 8)u`; for `c ≠ 0, 8` every solution of the member `8 − c` is
    `Φ_c` of one of the member `c`.
  - `(Φ_c u)(τ + 1) = −Φ_c(u(· + 1))(τ)`, `(Φ_c u)(−1/τ) = −Φ_c(u(−1/·))(τ)`.
  - `u₁Φ_cu₂ − u₂Φ_cu₁ = 24E₄(2πi)⁻¹W(u₁, u₂)/η¹² = w′E₄/η⁸`.
  - `χ^{E₇}₀ = Φ₁χ₁/12`, `χ^{E₇}₁ = −Φ₁χ₀/12` solve `ϑ₂ϑ₀y = (77/576)E₄y`, span its solutions,
    have `T = diag(e(−7/24), e(11/24))`, `S = (1/√2)[[1, 1], [1, −1]]`, and
    `χ_{E₈} = χ^{A₁}₀χ^{E₇}₀ + χ^{A₁}₁χ^{E₇}₁`.
  - `Φ₈χ_{E₈} = 0`; a solution of the member `8` with `y(τ + 1) = −y(τ)` has
    `24E₄ϑ₀y + 8E₆y = κη¹²`.
- **Classical link.** The pairing of the `ℓ = 0` two-character theories by `c̃ = 8 − c` as cosets
  of `(E₈)₁` (Gaberdiel, Hampapura and Mukhi, arXiv:1602.01022 §4.1, checked 7 Dec 2026; they use
  the coset construction, and no differential operator between the equations was found there or in
  arXiv:1910.02973, 1803.11281), the `(E₇)₁` modular data and the conformal embedding
  `(A₁)₁ × (E₇)₁ ⊂ (E₈)₁` (Kac and Peterson; Goddard, Kent and Olive `[memory]`); the first
  Rankin–Cohen bracket (Rankin 1956, Cohen 1975 `[memory]`). The list's `c = 2/5` is Lee–Yang's
  effective central charge (its central charge is `−22/5`; `λ` depends on `c(c + 4)`, so `c` and
  `−4 − c` label the same equation). Our links that reached them: §1y's basis
  `J^cusp_{16,1} = ℂE₆φ_{10,1} ⊕ ℂE₄φ_{12,1}` (which gives `ΔE_{4,1} = (E₄φ_{12,1} −
  E₆φ_{10,1})/12` and suggested `Φ₁`), and 1.135's `W(χ₀, χ₁) = πiη⁴`, which is the coset
  identity. No novelty is claimed.
- **Could parallel.**
  - `Φ_c` is a first-order differential operator between rank-two local systems on the modular
    curve, with `Φ_{8−c}Φ_c` a scalar: an isomorphism of flat bundles twisted by the sign
    character. The coset pairing is its graph: `⟨u, Φ_cu′⟩` lands in the line of `χ_{E₈}`.
  - The same shape as 1.134's companion matrix: there the heat operator moves along a Jacobi
    ladder at fixed `c = 1`; here `Φ_c` moves across the list at fixed `E₈`.
  - Physically, `Φ_c` is the commutant map in `(E₈)₁`: it sends the characters of a theory to
    those of its coset partner (A37, B6).
  - Fibre: `E₈ → θ_{E₈} = E₄ → [E₄, ·]₁` — the same `E₄` that starts 1.128's chain
    (`θ_{E₈}(τ, z) → E_{4,1} → …`) now acts on characters by its first Rankin–Cohen bracket. Each
    equation also has a second partner `12 + c` through the label `−4 − c` (for the semion, `c = 13`
    with a negative coefficient: not a character).

### 1.138 The `E₈` root line is `η⁷` times the `E₇` characters against the `A₁` thetas: `θ_{E₈}(τ, zα) = η⁷(χ^{E₇}₀θ_{1,0} + χ^{E₇}₁θ_{1,1})`, through `Δ·E_{4,1} = (E₄φ_{12,1} − E₆φ_{10,1})/12` (7 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Braiding/E7Theta.lean`. Account
  `docs/S76-BRAIDINGS.md` §1ac. Names: `deltaLine`, `deltaLineC`, `hasSum_deltaLine`,
  `deltaLineCoeff`, `deltaLineCoeff_nonpos`, `deltaLineCoeff_mem`, `deltaLineCoeff_three`,
  `deltaLineCoeff_four`, `deltaLineCoeff_eq`, `compDelta`, `b_compDelta`, `comp_compDelta`,
  `compTwelve_eq`, `serreC_eta_nineteen`, `comp_compDelta_zero`, `comp_compDelta_one`, `e41Comp`,
  `e41Comp_zero`, `e41Comp_one`, `e8Line_eq_sum`, `e8Line_eq_e7`.
- **Statement.**
  - `Δ·E_{4,1}` is a Jacobi cusp form of weight 16 and index 1 with `d(3) = 0`, `d(4) = 1`, so
    `Δ·E_{4,1} = (E₄φ_{12,1} − E₆φ_{10,1})/12` on discriminant functions.
  - Its theta components are `(E₄h¹²_μ − E₆h¹⁰_μ)/12 = η³¹χ^{E₇}_μ`.
  - `E_{4,1}(τ, z) = θ_{E₈}(τ, zα) = η⁷(χ^{E₇}₀θ_{1,0} + χ^{E₇}₁θ_{1,1})`.
- **Classical link.** The branching of `θ_{E₈}` along `A₁ ⊕ E₇ ⊂ E₈` and of the `(E₈)₁` basic
  representation under `(A₁)₁ × (E₇)₁` (Kac and Peterson; Eichler and Zagier `[memory]`). Our
  links that reached it: 1.131's `J^cusp_{16,1}` basis with `Δ` as the bridge from non-cusp to cusp
  forms, 1.133's components, 1.137's `Φ₁`. No novelty is claimed.
- **Could parallel.**
  - Two routes to `E₇` agree: an operator on the semion's equation (`Φ₁`, 1.137) and the lattice
    (`E₇ = α^⊥ ⊂ E₈`). The duality `c ↔ 8 − c` is the orthogonal complement in `E₈`, on characters.
  - Fibre: `E₈ → θ_{E₈}(τ, zα) = E_{4,1} → (h₀, h₁) = η⁷χ^{E₇}`, the same chain as 1.128
    (`E_{4,1} → Θ⁽²⁾ → H(3, N)`), now ending in characters instead of class numbers.
  - The device "multiply by `Δ` to reach the cusp space, divide afterwards" works for every
    non-cusp Jacobi form of index one.

### 1.139 Two-dimensional `SU(2)` Yang–Mills is a heat sum over dimensions:  weak coupling gives `ζ(2g − 2)`, the Mellin transform is `Γ(s)ζ(2s + 2g − 2)`, and on the torus strong/weak duality is theta inversion (7 Dec 2026)

- **Status.** Lean, standard axioms; a toy model. `TauTrack/YangMills/` (`Partition`, `Mellin`, `Torus`,
  `Verlinde`). Account `docs/S77-LADDERS.md` §A. Names: `partitionFn`, `heatSum`, `summable_ymTerm`,
  `summable_ymTerm_of_two_le`, `partitionFn_eq`, `tendsto_partitionFn_zeta`, `tendsto_partitionFn_bernoulli`,
  `mellin_heatSum`, `partitionFn_one_eq_jacobiTheta`, `tsum_int_exp_sq_inversion`, `partitionFn_one_instanton`,
  `tendsto_sqrt_mul_partitionFn_one`, `verlinde`, `verlinde_one`, `verlinde_level_one`, `verlinde_level_two`,
  `verlinde_level_four`.
- **Statement.**
  - `Z_g(t) = Σ_{n≥1} n^{2−2g}e^{−t(n²−1)}` converges for `t > 0`, and for `t ≥ 0` when `g ≥ 2`, and
    `Z_g(t) → ζ(2g − 2)` as `t → 0⁺` for `g ≥ 2`.
  - `∫₀^∞ t^{s−1}F_g(t)dt = Γ(s)ζ(2s + 2g − 2)` for `Re s > max(0, (3 − 2g)/2)`, where `Z_g = e^tF_g`.
  - `Z_1(t) = e^t(θ(it/π) − 1)/2`, and `Σ_{n∈ℤ}e^{−tn²} = √(π/t)Σ_{m∈ℤ}e^{−π²m²/t}`.
  - The Verlinde numbers of `SU(2)_k` at `g = 1` and at levels 1, 2 and 4 in every genus; `V_g(1) = 2^g`.
- **Classical link.** Migdal (1975), Witten (1991, 1992) and Verlinde (1988) `[memory]`: the weak-coupling limit is
  Witten's volume `2ζ(2g − 2)/(2π²)^{g−1}` of the moduli space of flat `SU(2)` connections, and the `m`-sum is the
  instanton expansion. Our links that reached them: S73's Mellin method (`mellin_heatMoment`), S73's theta inversion
  (`jacobiTheta_I_inv`), and the semion as `SU(2)₁` (1.85). No novelty is claimed.
- **Could parallel.**
  - Fibre: the theta inversion. It is the torus duality here, Hecke's inversion in 1.101, and the `S` of every Weil
    representation (1.89).
  - `V_g(1) = 2^g` is the dimension of the Weil representation of the semion on `(ℤ/2)^g`. Every abelian braiding of
    S76 has Verlinde numbers `|A|^{g}` in the same way; `SU(2)_k` for `k ≥ 2` is the first non-abelian case.
  - The same `ζ(2g − 2)` appears three ways: weak coupling, the large-level limit of `V_g(k)`, and a special value of
    the Mellin transform.

### 1.140 At the seed of the Weil family the Weil classes are products of divisor classes:  `det_K = −½·Ω_ℂ ∧ Ω_ℂ`, so `hseed` holds at `k = 2` for every `Alg` containing divisor products (7 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/HodgeSeed/SeedDischarge.lean`. Account `docs/S77-LADDERS.md` §D.
  Names: `IsDivisorForm`, `isDivisorForm_formRe`, `isDivisorForm_formIm`, `isDivisorForm_formMix`, `weilForm_two`,
  `weilRe_two_eq`, `weilIm_two_eq`, `weil_mem_divisorProducts`, `divisorProducts_le_hodge`, `hseed_two`,
  `weil_algebraic_on_weilFamily_two`, `weil_algebraic_on_seedFamily_two`, `weilFamily_two_hypotheses_hold`.
- **Statement.** On `ℂ^{2⊕2}`, `det_K = −½(R + iM)∧(R + iM)` with `R`, `M` real combinations of the three divisor
  classes of the seed `X × X` (`p₁*Θ`, `p₂*Θ`, `m*Θ − p₁*Θ − p₂*Θ`). Hence both Weil classes are sums of products of
  two divisor classes there, and S52's transport theorem needs only `SemiregularTransport` and the fact that
  algebraic classes contain products of divisors.
- **Classical link.** Weil classes are algebraic on `X × X` because they are products of divisors there; Markman's
  deformation argument carries them along the family (Weil 1977; van Geemen 1994; Markman `[memory]`). Our links
  that reached it: S47's seed member, S48's stage 6(a) square `(B − dA + √−d·π)²/2`, the Pfaffian through TauCeti's
  `det_fin_four`. No novelty is claimed.
- **Could parallel.**
  - Fibre: the Pfaffian. The top exterior power of a symplectic form is `k!·Pf(Ω)` times the volume form, so the
    Weil class `det_K` is a multiple of `Ω_ℂ^{∧k}`. In every `k` this would give the seed once `Λᵏ` is in Lean
    (CS5).
  - The three divisor classes `A`, `B`, `π` are the four curves' `E × 0`, `0 × E`, `Δ − …` of the four-curves
    base case (S43) lifted to `X × X`.

### 1.141 `Ш[n]` crosses an isogeny of degree prime to `n`, and BSD for 27a3 is `#Ш = 1`:  the rank clauses of the rank-0 rungs with the fewest inputs (7 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/BSDLadder/` (`RankClause`, `ShaTwoCremona`, `Velu11`, `Newform11`).
  Account `docs/S77-LADDERS.md` §C. Names: `analyticOrderAt_eq_finrank_27a3`, `birchSwinnertonDyer_27a3_iff`,
  `birchSwinnertonDyer_27a3_of_torsionBy`, `traces_iff_modularity_11a1`, `analyticOrderAt_eq_finrank_11a1_of_traces`,
  `torsionBy_sha_eq_bot_of_hom`, `torsionBy_sha_eq_bot_of_hom_dual`, `phi11`, `degree_phi11`,
  `torsionBy_sha_E11Q_eq_bot_iff`, `sha_torsionBy_two_E11Q`, `birchSwinnertonDyer_11a1_of_traces_odd`,
  `sha_torsionBy_two_curve37a1/389a1/5077a1`, `newform11TC`, `analyticRank_newform11TC_eq_zero`.
- **Statement.**
  - For an isogeny `φ` and `gcd(n, deg φ) = 1`, `Ш(E)[n] = 0 ↔ Ш(E′)[n] = 0`.
  - The Vélu quotient of 11a3 by `⟨(0, 0)⟩` is 11a1, of degree 5; so `Ш(11a1)[2] = 0`.
  - The rank clause of BSD holds for 27a3 with no input, and for 11a1 from the Eichler–Shimura traces alone.
  - BSD for 27a3 is equivalent to `Finite Ш → #Ш = 1`.
- **Classical link.** `φ̂ ∘ φ = [deg φ]` on Selmer and `Ш` (Cassels; Silverman ch. X `[memory]`); Vélu's formulas
  (1971); the BSD quotient of 27a3 with `#Ш = 1` (Rubin 1987, Cremona's tables `[memory]`). Our links that reached
  them: TauCeti's `shaMap_dual_shaMap` and Vélu isogeny, S52's `veluX11`, S56's `L(f, 1) = Ω/9`. No novelty is claimed.
- **Could parallel.**
  - Fibre: the degree. Information prime to the degree passes through an isogeny unchanged; at the degree it can
    change (`Ш(11a1)[5]` against `Ш(11a3)[5]`, review §1.1 item 6).
  - The same transfer works for Selmer groups and for every isogeny of the four curves (`E_i`, `E_ρ` and their
    `2`- and `3`-isogenous partners).

### 1.142 The Galerkin flow is global and stays in the truncation subspace; the infinite dyadic model is well posed in `sup_j λ^j|a_j|` and blows up (8 Dec 2026)

- **Status.** Lean, standard axioms. Files `S73/GalerkinExistence.lean` (commit `30d228a`) and
  `S73/DyadicExistence.lean` (commit `2b0ee75`); S73-PLAN §16. Main results:
  - `F_mem_V`, `exists_galerkinSolution`, `galerkinSolution_unique`, `energy_antitone`,
    `exists_galerkinSolution_ball`, `exists_beltrami_flow`;
  - `exists_local`, `eqOn_sol`, `regularSolution_amp`, `lifespan_le_sol`, `add_mem_reach`,
    `blowup`, `blowup_of_nonneg`, `blowup_unit`.
- **Statement.**
  - On a symmetric set of modes the Galerkin field maps real divergence-free fields to real
    divergence-free fields. From such data the Galerkin system has a unique solution for all
    `t ∈ ℝ` and every `ν`, with `E(t) ≤ E(0)e^{κ|t|}`. On the lattice balls `S_N` the energy and
    helicity identities hold along it.
  - In `b_j = λ^j a_j` the inviscid dyadic field is a bounded quadratic map of `ℕ →ᵇ ℝ`. Solutions
    exist locally, are unique, continue while bounded, and are regular solutions in the sense of
    §9.2. For `H(0) = ∑ q^j a_j(0) > 0` the maximal time is at most
    `1/((q − 1)(1 − q/λ)H(0))`, and the norm `sup_j λ^j|a_j|` is unbounded there. One excited
    shell blows up before `4λ/(λ − 1)²`.
- **Classical link.** Our links reached the following classical results:
  - the Faedo–Galerkin method (Leray 1934, Hopf 1951);
  - local well-posedness and blow-up of the inviscid dyadic model (Katz–Pavlović 2005,
    Kiselev–Zlatoš 2005, Cheskidov 2008).
  No novelty is claimed.
- **Could parallel.**
  - Fibre: the energy. Energy-neutrality of the nonlinearity gives both global Galerkin existence
    (`|E'| ≤ κE`) and the dyadic model's conserved energy. Blow-up happens in the stronger norm
    `sup_j λ^j|a_j|`, the cascade rather than growth.
  - The viscous dyadic model needs Duhamel's formula (S73-PLAN §16.3 (a)).

### 1.143 Lerch's formula is Stirling's formula: `∂ₛζ(0, a)` and `log Γ(a)` share the remainder `∫₀^∞ P(t)/(t + a)² dt` (8 Dec 2026)

- **Status.** Lean, standard axioms. `Zeros/LerchStirling.lean`: `fractQuad`, `stirlingKernel`,
  `interval_identity`, `partial_identity`, `hurwitzZeta_eq_of_one_lt_re`,
  `differentiableOn_stirlingKernel`, `eqOn_cutDomain`, **`hurwitzZeta_eq_stirlingKernel`**,
  `stirlingKernel_zero`, **`deriv_hurwitzZeta_zero`**. It replaced the PaperLib copy
  `S73/PaperLibLerch.lean` (deleted), and feeds `S73/EtaSqrtTwoLerch` and `S73/ChowlaSelbergGamma`.
- **Statement.** Let `P(t) = (fract t − fract t²)/2`, the periodic quadratic with `0 ≤ P ≤ 1/8`.
  For `a ∈ (0, 1]`, `Re s > −1`, `s ≠ 1`:
  `ζ(s, a) = a^{1−s}/(s − 1) + a^{−s}/2 + s(s + 1) ∫₀^∞ P(t)(t + a)^{−s−2} dt`.
  At `s = 0` the kernel is Stirling's remainder in Stieltjes form,
  `log Γ(a) = (a − ½) log a − a + ½ log 2π + ∫₀^∞ P(t)/(t + a)² dt`, so
  **`∂ₛζ(0, a) = log Γ(a) − ½ log 2π`**.
- **How.** On each `[n, n + 1]` the fundamental theorem of calculus for `q g′ − q′ g`
  (`q(u) = (u − u²)/2`, `q″ = −1`, `g = (t + a)^{−s}`) gives
  `s(s + 1)∫ₙ^{n+1} P g_{s+2} = (g(n) + g(n + 1))/2 − ∫ₙ^{n+1} g`; summing and letting `N → ∞`
  gives the formula for `Re s > 1`; Tau Ceti's holomorphy of dominated parametric integrals and the
  identity theorem on the cut half-plane `{Re s > −1} ∖ [1, ∞)` (star-shaped about `0`) carry it to
  `Re s > −1`. Differentiating the three terms at `0` gives `a log a − a`, `−½ log a` and the
  remainder. No convexity, no Bohr–Mollerup, no Stieltjes constants.
- **Classical link.** Our route reached Lerch's formula (1894) `[memory]`, through Stirling's
  remainder in Stieltjes's form `[memory]` and the second-order Euler–Maclaurin continuation of
  Hurwitz's zeta function. No novelty is claimed.
- **Could parallel.**
  - Fibre: the one periodic kernel `P`. The same `P` controls `log Γ` (Stirling) and `ζ(s, a)` near
    `s = 0` (Hurwitz), so a zeta-regularised product is a Stirling remainder:
    `∏_{n ≥ 0}(n + a) = √(2π)/Γ(a)`. Physically, a one-loop determinant of a ladder with spacing 1
    and offset `a`: the same regularisation as the partition functions of the 2D Yang–Mills toy (1.139).
  - Higher derivatives `∂ₛ^k ζ(0, a)` should come from the same kernel with `log^k (t + a)` weights.

### 1.144 The Fontaine–Laffaille functor in rank one on `O_{ℚ̄_p}/p`: jump `j` goes to `ω^j ⊗ unr((−1)^j u)`, and the Kummer character of `−p` reduces to Serre's `ω` (8 Dec 2026)

- **Status.** Lean, standard axioms. `FontaineLaffaille/{WildPeriod, RankOneWild, WildGalois, SerreOmega,
  WildInertia}.lean`, on S74's `GaloisSelmer/FLRankOne.lean` (`flPeriod`, `homRankOneEquiv`, `flPeriodHom`), Mathlib's
  `PadicAlgCl` and TauCeti's henselian valuation ring and `inertiaKummerCharacter`. Main names: `wildPeriod`,
  `exists_pow_eq_neg_p`, `exists_pow_eq_near`, `mem_rankOne_wild_iff`, `homRankOneWildEquiv`,
  `nat_card_hom_rankOne_wild`, `hom_rankOne_wild_galois`, `hom_rankOne_wild_inertia`, `hom_rankOne_wild_frob`,
  `coe_inertiaKummerCharacter_neg_p`, **`kummerRed_eq_omega`**, **`redRoot_inertiaKummerCharacter_eq_omega`**.
- **Statement.** Let `O` be the valuation ring of `ℚ̄_p`, `A = O/p`, and `π ∈ O` with `π^{p−1} = −p`. With
  `Fil^i A = π^i A` and `φ_i(π^i y) = (−1)^i π^i y^p`, `A` is a Fontaine–Laffaille period object over `𝔽_p`. For
  `u ∈ 𝔽_p^×` and `0 ≤ j ≤ p − 2`, `Hom(M_j(u), A)` has exactly `p` elements: the `𝔽_p`-line spanned by `π^j α`,
  `α^{p−1} = (−1)^j u`. `σ ∈ G_{ℚ_p}` acts on it by `ω(σ)^j · (σα/α mod 𝔪)`, so `T*(M_j(u)) = ω^j ⊗ unr((−1)^j u)`. Here
  `σπ/π mod 𝔪 = ω(σ)`, the mod-`p` cyclotomic character, for every `p` and every `σ`.
- **How.** Rank one: a solution `π^j y` needs `y^p − cy ∈ π^{p−1−j}O`; the `p` roots of `Y^p = cY` are pairwise at
  distance 1 (`∏_{ζ ≠ 1}(1 − ζ) = p − 1` over `μ_{p−1}`), so `y` is near exactly one of them. Serre's `ω`:
  `p = (ζ − 1)^{p−1} ∏_k (1 + ζ + ⋯ + ζ^k)`, the product is `≡ −1` (Wilson), so `π/(ζ − 1)` is a unit whose
  `(p − 1)`-th power is `≡ 1`, and `σπ/π ≡ σ(ζ − 1)/(ζ − 1) ≡ a` when `σζ = ζ^a`.
- **Classical link.** Our route reached Fontaine–Laffaille's computation of rank-one objects (1982) and Serre's
  fundamental character of level 1 (1972) `[memory]`. No novelty is claimed.
- **Could parallel.**
  - Fibre: one uniformiser `π = (−p)^{1/(p−1)}` carries both the filtration (jumps) and the inertia character, so
    "jump `j` ↦ `ω^j`" is one fact seen twice.
  - The limit found on the way: on this period `φ_i(Fil^i) ⊆ Fil^i`, so the non-split extension of `M_j` by `M_0` has
    only `p` morphisms to `A`, not `p²`. Exactness in rank two needs units in `φ_j(Fil^j)`: Fontaine's `A_cris/p` with
    divided powers, or Breuil's period. That is the next construction for the wall (S74 §4 (c)).

### 1.145 Hodge = Tate for `E_ρ × E_ρ` with the genuine Galois action: `ℤ[ρ]` acts on `T_ℓ`, Galois conjugates it through `ζ`, and the invariant classes have rank 3 over `ℚ`, 4 over `ℚ(√−3)` (8 Dec 2026)

- **Status.** Lean, standard axioms, no named inputs. `TauTrack/HodgeRho/{EisensteinCM, EtaleRho, TateRho}.lean`, on
  Zeta12's `NSRho`, `conjRho`, `TatePoleRho`, `H2FunRho`, `IdealSumRho` and S75's étale template. Main names:
  `cubeAut_some`, `cubeAut_cubeAut_add`, `tateEis`, `tate_eisCM_galois`, `tateEis_other_root`, `tateEis_injective`,
  `classEis_conjRho`, `cycleClassRho_galClassRho`, `cycleClassRho_injOn`, `mem_etaleInvRho_iff`,
  `etaleInvRho_eq_fixedRho`, `etaleInvRho_eq_NSRho`, `finrank_etaleInvRho`, `tateEis_galois_iff`,
  **`tate_ErhoErho_rat_etale`**, **`tate_ErhoErho_eis_etale`**, **`tate_ErhoErho_cyclotomic_etale`**,
  `tate_ErhoErho_rat_package`, `galoisInvRho_primesNotThree_eq_etaleInvRho`, `ladderRho_rat_etale`.
- **Statement.** For `E_ρ : y² + y = x³` (27a3) and a primitive cube root `ζ`, `[ζ](x, y) = (ζx, y)` is a group
  automorphism with `[ζ]² + [ζ] + 1 = 0`, giving a ring map `ℤ[ρ] → End(T_ℓ E)` with `σ ∘ T_ℓ[α]_ζ = T_ℓ[α]_{σζ} ∘ σ`.
  A class of `NS(E_ρ × E_ρ)` is realised as `(x₁₃, x₂₄, T_ℓ[α(x)])`, injectively. Its realisation is
  `Gal(ℚ̄/ℚ)`-fixed exactly when the class is fixed by the conjugation `conjRho`. So:
  - over `ℚ`, the pole of `L(H²(E_ρ × E_ρ), s) = ζ(s−1)³L(χ₋₃, s−1)L(ψ², s)` at `s = 2` has order 3, the rank of the
    étale-invariant classes, for every prime `ℓ`;
  - over `ℚ(√−3)`, every class is invariant, and `(ζ(s−1)L(χ₋₃, s−1))⁴L(ψ², s)²` has a pole of order 4, the Hodge
    rank; over any `K` with `IsCyclotomicExtension {3} ℚ K` the ideal sum `LH2Eis K` equals that product.
  - The ladder: `ρ_F = 2 + rank End_F(E_ρ)`, and `T_ℓ[α]` is Galois-equivariant exactly when `α` is defined over `F`.
- **Classical link.** The shape of Tate's conjecture for `E × E` with CM, here for `ℤ[ρ]` (Tate 1965; for CM products
  classical); the automorphisms of `j = 0` curves (Silverman, *AEC* III.10.1); the shape of Faltings's isogeny
  theorem on the `ℤ[ρ]` sublattice `[memory]`. Our links that reached them: the change of variables `(ζ², 0, 0, 0)`
  as the CM action (TauCeti has only the Gaussian `CMAction`), the conjugation of `T_ℓ[α]` through `σζ`, and the
  Zeta12 ideal sums for `ψ²`. No novelty is claimed. The identification of the target with
  `H²_ét(E × E, ℤ_ℓ(1))` (Künneth, Weil pairing) is not formalised, as in S75.
- **Could parallel.**
  - Fibre: with S75's `E_i × E_i`, the two halves of `ℚ(ζ₁₂)` now carry the same theorem, ranks `3 → 4` over `ℚ` and
    the CM field. The quadratic character in the middle factor (`χ₋₄`, `χ₋₃`) is the parity of the swap: the
    Galois-odd chord `Γ_α ↦ Γ_ᾱ`.
  - Done the same day (`HodgeRho/{FrobeniusRho, EisensteinHom}.lean`, no named inputs):
    - the genuine Frobenius: `cycleClassRho_frobClassRho` (`cl(Frob_p x) = σ·cl(x)` for every Frobenius lift at
      `p ≠ 3`), `etaleInvFrobRho_eq`, and the pole theorems restated with it (`tate_ErhoErho_rat_frobLift`,
      `tate_ErhoErho_ideals_frobLift`), the twin of S62 `GaloisFrobenius`;
    - a TauCeti `CMAction` for `ℤ[ρ]`: `[ρ]` is the isogeny of the change of variables `(ζ, 0, 0, 0)`,
      `rhoHom_mul_self_add` (`[ρ]² + [ρ] + 1 = 0` in `Hom W W`, by tautological points), `eisCM`,
      `tateEis_eq_tateEnd_comp`; and `hasGeometricCM_of_isJZeroNF` (every `y² + a₃y = x³ + a₆` has geometric CM,
      in every characteristic), the twin of TauCeti's `hasGeometricCM_of_a₆_eq_zero`.
  - Open: `σ(eisCM_ζ α) = eisCM_{σζ}(α)` at the level of `Hom`; surjectivity of `eisCM` onto `End` over `K̄` in
    characteristic 0.

### 1.146 The viscous dyadic model is well posed by Duhamel's formula and blows up for large data; the Galerkin system is a flow `Flow ℝ (V S)` (8 Dec 2026)

- **Status.** Lean, standard axioms. Files `S73/DyadicViscousExistence.lean` (commit `1802dea`),
  `S73/GalerkinFlow.lean` (commit `0501481`), and `dist_sol_le` in `S73/DyadicExistence.lean`
  (with `abs_sub_le_solV`, commit `ccf706e`); S73-PLAN §17. Main results:
  - `exists_localV`, `abs_sub_le_solV`, `eqOn_solV`, `add_mem_reachV`, `lifespan_le_solV`,
    `blowupV`, `blowupV_unit`;
  - `flowMap_add`, `galerkinSolution_flowMap`, `flowMap_restrict`, `En_flowMap_inviscid`,
    `exists_dist_traj_le`, `continuous_flowMap`, `galerkinFlow`, `galerkinFlowBall`,
    `homeomorph_flowMap`;
  - `dist_sol_le`.
- **Statement.**
  - The dissipation `νκ^j` of the viscous dyadic model is unbounded but diagonal. Duhamel's
    formula makes the model a contraction on paths `ℕ →ᵇ (ℝ →ᵇ ℝ)`, with modes continuous in
    time.
  - Solutions exist locally, depend Lipschitz-continuously on the data, and continue while
    bounded.
  - In Katz–Pavlović's range `qκ² < λ` (`β + 4α < 1`), assume
    `ν²/((q − 1)(1 − qκ²/λ)) < (q − 1)(1 − q/λ)H(0)²/2`. Then the maximal time is at most
    `4/((q − 1)(1 − q/λ)H(0))`, and the norm `sup_j λ^j|a_j|` is unbounded there.
  - The Galerkin system on a symmetric `S` is a continuous `ℝ`-action on `V(S)`, for every `ν`.
    Orbits are exactly the Galerkin solutions, each `φ_t` is a homeomorphism, and for `ν = 0`
    each energy sphere is invariant.
- **Classical link.** Our links reached the following classical results:
  - the mild (Duhamel) formulation of Kato and Fujita–Kato;
  - viscous blow-up of the dyadic model for `α < 1/4` (Katz–Pavlović 2005);
  - the Galerkin flow of Leray (1934) and Hopf (1951), as a Mathlib `Flow`.
  No novelty is claimed.
- **Could parallel.**
  - Fibre: the energy again. Energy neutrality of the nonlinearity is what makes the Galerkin
    flow global and the inviscid flow live on spheres.
  - The time direction: the dissipative semigroup only runs forwards. Blow-up is proved forwards
    from data (shift `t₁ → 0⁺`), and the Galerkin flow runs both ways.
  - Next (not agreed): Leray–Hopf limits in Fourier variables (Arzelà–Ascoli per mode,
    compactness of the countable product, tails from the dissipation integral); Liouville for
    the inviscid flow (Lee 1952); Cheskidov's `α < 1/3`.

### 1.147 The plus space carries Kohnen's Hecke algebra, and the Shimura lift exists on coefficients: `c(tn²) = c(t)·λ(n)` with `λ` a Hecke eigensystem of weight `2k − 2`, and Cohen's numbers lift to `σ_{2k−3}` (8 Dec 2026)

- **Status.** Lean, standard axioms, no named inputs. `TauTrack/ShimuraKohnen/{HeckePlus, ShimuraPlus,
  CohenEisenstein}.lean`; calibration `scripts/numerics/shk_cohen_kohnen.py` (exact, over `ℚ`). Main names:
  `kohnenT_mem`, `kohnenTEnd`, `jc_kohnenT`, `toPlusCuspForm_jacobiHecke`, `plusHecke`, `kohnenT_comm`,
  `exists_common_eigenform`, `ray_local`, `ray_eq`, **`shimuraLift_eq`**, `heckeAF_prime`, `heckeAF_rec`,
  `shimuraLift_independent`, **`shimura_plusCuspForm`**, `shimura_phiTen/Twelve/Fourteen`, `eigen_of_coeff_zero`,
  `heckeAF_eisEigen`, `cohen_relation`, `shimuraLift_eisenstein`, `finrank_jacobiOneCoeffs_eq_dimM`.
- **Statement.**
  - Kohnen's `T(p²)`, `c(N) ↦ c(p²N) + (−N/p)p^{k−2}c(N) + p^{2k−3}c(N/p²)`, preserves `J^cusp_{k,1}` and is the
    Jacobi `T_J(p)` (Eichler–Zagier 4.5) under `φ ↦ h`, so `S⁺_{k−½}(Γ₀(4))` is Hecke-stable. The `T(p²)` commute for
    all `p`, `2` included, and a nonzero `S⁺_{2m−½}` has a common eigenform.
  - For an eigenform and every fundamental `t` of the plus space, `c(tn²) = c(t)·ρ_t(n)` with local factor
    `(1 − (−t/p)p^{k−2}X)/(1 − λ_pX + p^{2k−3}X²)`; at `p = 2` the plus-space support does the work of `p² ∤ t`.
  - Shimura's lift `A_t(n) = Σ_{d∣n}(−t/d)d^{k−2}c(tn²/d²)` equals `c(t)·λ(n)`, with `λ` multiplicative, `λ(p) = λ_p`
    and the Hecke recursion of weight `2k − 2`; `c(t′)A_t = c(t)A_{t′}`. Explicit at `19/2 ↔ 18`, `23/2 ↔ 22`,
    `27/2 ↔ 26` (`λ₂ = −528, −288, −48`, the `a₂` of `ΔE₆`, `ΔE₄E₆`, `ΔE₄²E₆`).
  - An eigenvector with `c(0) ≠ 0` has the eigenvalues `1 + p^{2k−3}` of `E_{2k−2}`; its lift is `c(t)σ_{2k−3}`, and
    Cohen's relation holds. `dim J_{k,1} = dim M_{2k−2}` for even `k ≥ 4`, `k ≠ 6`.
  - Calibration: `T(4)`, `T(9)` on `S⁺_{31/2}` have the characteristic polynomials of `T₂`, `T₃` on `S₃₀`; Cohen's
    `H(k − 1, N)` is `T(p²)`-eigen for `k ≤ 10`, `p ≤ 7`; the `E₈` root-line counts are `H(3, N)/ζ(−5)`.
- **Classical link.** Kohnen's plus space and its Hecke-equivariant `J_{k,1} ≅ S⁺_{k−½}` (Kohnen 1980; Eichler–Zagier
  Theorem 5.4, cusp part); Shimura's lemma on `c(tn²)` and the formal correspondence (Shimura 1973); Cohen's numbers
  and relations (Cohen 1975) `[memory]`. Our links that reached them: the Maass lift with the Eichler–Zagier §6
  intertwining (S66 `Hub/`), and the Bell/Euler-product hub (`CauchyDirichlet/Bell`, `Hub/RamanujanEuler.cohenAF`
  extended from `σ₁` to `σ_{2k−3}`). No novelty is claimed.
- **Not yet.** That `Σ λ(n)qⁿ` is a modular form in `S_{2k−2}`: the Shimura correspondence proper. Routes compared in
  `ShimuraPlus.lean`'s docstring: the Niwa–Shintani lift in Borcherds' form for `A₁ ⊕ U` (recommended: its theta
  kernel uses the Weil representation of `Braiding/RankOnePlus.lean`, so the work is the unfolding); Shimura's
  converse-theorem route (blocked: no Hecke converse theorem and no Eisenstein series with character in Mathlib or
  TauCeti, searched 8 Dec 2026); Zagier's kernel `f_{k,D}` (period polynomials, `Cohomology/PeriodCocycleIff.lean`).
  The Eisenstein part as forms needs `E_{k,1}` for general `k`, the space `M⁺`, and `c(t) = L(2 − k, χ_{−t})/ζ(3 − 2k)`
  (Eichler–Zagier 2.1).
- **Could parallel.**
  - Fibre: the Bell hub again. The mechanism that makes `τ` a character of `Λ` makes the coefficients of a
    half-integral weight eigenform along a square class `tn²` an Euler product of weight `2k − 2` times one number
    `c(t)`. Which number is Waldspurger's question: `c(t)² ∝ L(f ⊗ χ_t, k − 1)` (Kohnen–Zagier), the next rung.

### 1.148 Fontaine–Laffaille in rank two on the truncated crystalline period `O/p`, `ϖ = p^{1/p}`: `φ_i(ϖ^i)` is a unit, the non-split extensions have `p²` morphisms, and `T*` is exact (8 Dec 2026)

- **Status.** Lean, standard axioms, no named inputs. `TauTrack/FontaineLaffaille/{PeriodCris, PeriodRankOne, RankTwo,
  RankTwoGalois}.lean`, on 1.144's wild period and S74's `FLRankOne`, `FLSplit`; account S74 §3c. Main names:
  `IsCrisPeriod`, `frobUnit`, **`crisPeriod`**, `crisPeriodGal`, `rankOne_cris_iff_wild`, `homRankOneCrisEquivWild`,
  `nat_card_hom_rankOne_cris`, `hom_rankOne_cris_inertia_omega`, `not_exists_section_extProj`, `extModuleOneIsoPeu`,
  `homExtEquiv`, `exists_root_integer`, `exists_crisPart`, **`nat_card_hom_ext_cris`**, **`nat_card_hom_ext_wild`**,
  `extProj_comp_injective`, `extIncl_comp_eq_zero_iff`, `exists_extIncl_comp_eq`, `exists_gal_eq_add_extProj_comp`,
  **`exists_galois_retraction_of_ker_le_fil`**.
- **Statement.** On `O = 𝒪[ℚ̄_p]`, take `ϖ` with `ϖ^p = p` and `A = O/p` with `Fil^i = ϖ^iA` and
  `φ_i(ϖ^iy) = (−1)^iy^p` (`0 ≤ i < p`). This is a filtered Frobenius object over `(𝔽_p, id, 0)` on which `G_{ℚ_p}`
  acts, and `φ_i(ϖ^i) = (−1)^i` is a unit, which the wild period of 1.144 lacks.
  - Rank one: its solutions are the wild ones for `(−1)^ju`, so `T*(M_j(u)) = ω^j ⊗ unr(u)`, Fontaine–Laffaille's own
    normalisation.
  - Rank two: for `M` the extension of `M_j(u)` by `M_0(u₀)` with class `c` (`1 ≤ j ≤ p − 2`), `M` does not split when
    `c ≠ 0`, and `#Hom(M, A) = p²` for every `c`, the peu ramifié `j = 1` (FLSplit's `peuModule`) included; on the wild
    period the same count is `p` when `c ≠ 0`. The equation is Artin–Schreier type, `Z^p = aZ + b`, with a root in `O`.
  - `0 → T*(M_j) → T*(M) → T*(M_0) → 0` is exact, the quotient is `unr(u₀)`, and inertia acts by `(ω^j, *; 0, 1)`.
  - Under FLSplit's hypotheses, `T*(E)` has a `G_{ℚ_p}`-equivariant retraction onto `T*` of the jump-`b` quotient: the
    FL splitting becomes a Galois splitting on this period.
- **Classical link.** `A_cris/(p, Fil^p) ≅ O_{C♭}/(p♭)^p ≅ O_C/p` with `p♭ ↦ p^{1/p}` (Fontaine 1994), stated in the
  docstring, not formalised; Fontaine's truncation of the valuation ring (1993 §3.2; TauCeti's
  `Valuation.PeriodTruncation`); Fontaine–Laffaille's exactness on weights `[0, p − 2]` (1982); Serre's peu ramifié
  classes (1987) `[memory]`. Our links: the sign comparison with the wild period, and the Artin–Schreier root.
  No novelty is claimed.
- **What stays cited.** The comparison: a crystalline lattice gives an FL module `E` with `T*(E)` on this period equal to
  the given representation (essential image, full faithfulness). Not yet proved: exactness for general `E` of length
  two (dévissage); the inertia-only form of non-splitting (needs a `σ ∈ I` with `ω(σ)^j ≠ 1`); for `j = 1`, the
  extension class as the Kummer class of a unit.
- **Non-split exactly when `c ≠ 0`** (same day, `RankTwoNonsplitField.lean`, `RankTwoNonsplit.lean`, no named inputs):
  `galois_splitting_iff`: `T*(M)` has a `G_{ℚ_p}`-stable line off the sub iff `c = 0`; `not_exists_stable_line` already
  for the `σ` fixing `ϖ`. Proof: the `p` roots of `u₀Z^p − (−1)^juϖ^jZ − (−1)^jc` are integral, simple and more than
  `‖ϖ‖^{p−j}` apart; they give every solution `x_j` (`exists_root_eq_of_sol`); a stable line would make every `σ`
  fixing `ϖ` fix a root, putting it in `ℚ_p(ϖ)`, where the norm gap of `Σ_{k<p} b_kϖ^k` rules it out
  (`not_root_eq_sum_varpi`). Our own route through `ℚ_p(p^{1/p})`.
- **Could parallel.**
  - Fibre: one uniformiser per period. `(−p)^{1/(p−1)}` carries the tame characters, `p^{1/p}` carries the divided
    Frobenius; rank one sees the first, rank two needs the second.
  - The wild count `p` against the crystalline `p²` is 1.144's limit made a theorem: the same extension, two periods.

### 1.149 `L′(f, 1) ≠ 0` for the theta-series newform of level 37, so its analytic rank is 1, and BSD's rank clause holds for 37a1 given the traces (8 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/BSDLadder/{Newform37Shells, Newform37, Rank37Integrals, Rank37Derivative,
  Rank37Clause}.lean`; calibration `scripts/numerics/l37_calibrate.py` (exact and interval arithmetic, nothing asserted
  as a float). One named input, `Traces37`: `a_p(E) = a_p(f)` for every prime `p ≠ 37` (Eichler–Shimura for `X₀(37)`);
  it mentions no `L`-value and no point of `E(ℚ)`, and `traces37_below_41` checks it at the eleven good primes below 41.
  Main names: `newform37`, `frickeSign_newform37`, `rootNumber_newform37`, `J_le`, `le_J`, `psi_inv`, `hasDerivAt_Λ37`,
  `integral_log_smul_psi`, **`S37_pos`**, `analyticOrderAt_Λ37`, **`deriv_L_newform37_ne_zero`**,
  **`analyticRank_newform37`**, `LFunction_E37Q_thirtyseven`, `traces_iff_coeffs37`, `modularity37`,
  **`analyticOrderAt_eq_finrank_37a1_of_traces`**.
- **Statement.**
  - `f = (θ_C − θ_D)/2` (S52, quaternion lattices of level 37) is a TauCeti `Newform 37 2`: shells counted to `m = 40`,
    multiplicity one for `T₂`, `T₃`, `T₅` by the Sturm bound, Fricke sign `+1`, root number `−1`.
  - With `ψ(t) = f(it/√37)` and `ψ(1/t) = −t²ψ(t)`, `Λ′(1) = 2∫₁^∞ log t·ψ(t) dt = 2·Σ a_m J(2πm/√37)`, where
    `J(y) = ∫₁^∞ log t·e^{−yt} dt` and `e^{−y}/(y(y + 1)) ≤ J(y) ≤ e^{−y}/y²`. The first term is at least `0.1664`, the
    terms `2 ≤ m ≤ 40` total at most `0.09` (exact `ℚ`), and the tail at most `0.0002` from the box bound
    `|a_n| ≤ (2n + 1)⁴`. So `L′(f, 1) ≠ 0`, the zero at `s = 1` is simple, and the analytic rank is 1.
  - `a₃₇(E) = −1` (38 points over `𝔽₃₇`) is a theorem, which discharges S51's input `LFunction37_apply_37`. Given
    `Traces37`, S51's `Modularity37` holds with `f = newform37`, and for every continuation `F` of `L(E, s)` near 1,
    `ord_{s=1} F = rank E(ℚ) = 1`: the rank clause in TauCeti's form.
- **Classical link.** The rapidly convergent series for `L′(f, 1)` at root number `−1` (Buhler–Gross–Zagier 1985;
  Cremona, *Algorithms*, §2.13) and `L′(37a1, 1) ≈ 0.3060` (calibration only); Eichler's theta series of quaternion
  orders for the newform; Mazur–Swinnerton-Dyer on 37a1 `[memory]`. Our links: the theta-series newform from S52, its
  lattice box count as the coefficient bound, and the Fricke sign read off from `a₃₇`. No novelty is claimed.
- **Could parallel.**
  - Fibre: the parity. The root number `−1` forces an odd order; the series makes it exactly 1; the descent of S51 makes
    the rank exactly 1. Three routes to one parity.
  - Open: `Traces37` in general (Eichler–Shimura, `T_p = Frob + Ver` on `J₀(37)`; no Jacobian of `X₀(N)` in the
    libraries); `L′(f, 1) = 2xS` as an equality; the leading coefficient (Gross–Zagier for the regulator of `(0, 0)`,
    and `Ш`).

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
| `ψ = Φ₁∘N₁ · Φ₂∘N₂`, so `L(ψ) = L(f₁ ⊗ η(2z)³η(6z)³)`; `L(P) = L(ψ)` by Weil (named input) | 1 Dec 2026 | S69, `PsiLSeries` |

### 1.150 Fontaine–Laffaille's input to S74 reduced to the comparison: inertia already sees the non-split extension, a Frobenius lift exists on the period, and given the comparison `ResSplit` holds under FLSplit's hypotheses and fails for `c ≠ 0` (8 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/FontaineLaffaille/{RankTwoInertia, PeriodFrob, RankTwoBridge}.lean`,
  on 1.148. Main names: `exists_mem_inertia_omega_eq`, `exists_mem_inertia_kummerRed_pow_ne_one`,
  `gal_eq_smul_of_inertia_fixed`, **`not_exists_inertia_splitting`**, `apply_eq_pow_of_isArithFrobeniusLift`,
  `hom_rankOne_cris_arithFrob`, `extIncl_comp_gal_of_arithFrob`, **`exists_frob_hom_rankOne_cris`**,
  `resSplit_of_stable_addSubgroup`, **`resSplit_of_flComparison`**, **`not_resSplit_of_flComparison`**.
- **Statement.**
  - Inertia: `ω` is onto `𝔽_p^×` on `I_{ℚ_p}` (TauCeti's `inertiaKummerCharacter_surjective` at the uniformiser `−p`),
    so for `1 ≤ j ≤ p − 2` some `σ ∈ I` has `ω(σ)^j ≠ 1`; for `c ≠ 0`, no line of `T*(M)` off the sub is stable
    under inertia alone. An inertia-stable line off the sub is fixed by inertia and then stable under all of
    `G_{ℚ_p}`, so 1.148's Galois statement and the inertia statement coincide.
  - Frobenius: an arithmetic Frobenius lift (TauCeti's `IsArithFrobeniusLift`, which exists) acts on
    `T*(M_j(u))` by `ζ̄(σ)^j·u` and on the quotient `T*(M_0(u₀))` by `u₀`. This removes S74's residue-field
    hypothesis on the Frobenius.
  - The bridge to S74: `σ : H → M₂(O)` with residue field `𝔽_p`, `E` with `FLSplit`'s hypotheses onto `M_j(u)`
    (`0 ≤ j ≤ p − 2`), and an additive bijection `Φ : k² ≃ T*(E)` equivariant along `κ : H → G_{ℚ_p}` give
    `ResSplit σ`, which `ribet_class_selmer` turns into the vanishing of the local restriction. Conversely, for the
    extension `M` with `c ≠ 0` (`1 ≤ j ≤ p − 2`) and `κ` reaching all of inertia, `¬ ResSplit σ`.
- **Named input.** Only the comparison `Φ` (with `κ`): the reduction of the crystalline lattice is `T*(E)` on this
  period. True by Fontaine–Laffaille (1982) with `A_cris/(p, Fil^p) ≅ O_C/p` (Fontaine 1994), cited; it does not
  contain the conclusion. The cited FL functor of S74 §3b shrinks to exactly this comparison.
- **Classical link.** Surjectivity of the tame character on inertia (Serre, *Propriétés galoisiennes* 1972, §1.3);
  "très ramifié" for `c ≠ 0` (Serre 1987) `[memory]`; Frobenius acting through `unr(u)` (Fontaine–Laffaille 1982).
  Our links: the counting argument (`p²` against `p`) that puts one of the two split lines off the sub, and the
  Frobenius lift on our own period. No novelty is claimed.
- **Not done.** The `j = 1` Kummer class (Serre's peu ramifié line) needs an explicit Kummer cocycle on `crisPeriod`;
  dévissage for general `E` of length two; the identification of the local group at `v` with `G_{ℚ_p}` (here `κ` is
  an input); the full residue-field Frobenius (`x ↦ x^p` on the residue field of `ℚ̄_p`).
- **Could parallel.** Fibre: one counting fact, `#T*(E) = p² > p = #T*(M_j)`, carries both directions of the local
  condition.

### 1.151 Toward the Shimura correspondence proper: `N = tf²` uniquely, the Hecke eigenvectors are exactly the ray-multiplicative functions, the Niwa theta kernel is modular in `z` and converges absolutely, and the Eisenstein line lifts to `M_{2k−2}(SL₂(ℤ))` (8 Dec 2026)

- **Status.** Lean, standard axioms, no named inputs. `TauTrack/ShimuraKohnen/{FundamentalClass, ThetaKernel,
  KernelConvergence, EisensteinLift}.lean`, on 1.147 and TauCeti's `BinaryQuadraticForm`. Main names:
  `exists_plusFundamental`, `plusFundamental_unique`, **`kohnenEigen_iff_ray`**, `exists_kohnenEigen`,
  `evalC_mul_conj`, `hyp_smul`, **`kernel_smul`**, `thetaLift_smul`, `majorant_eq`, `majorant_lower`,
  **`summable_niwaKernel`**, **`shimura_eisenstein_modular`**.
- **Statement.**
  - Every `N > 0` with `N ≡ 0, 3 (mod 4)` is `tf²` with `t` fundamental in the plus-space sense and `f ≥ 1`,
    uniquely. A function `c` supported on `N ≡ 0, 3` and vanishing for `N ≤ 0` is a `T(p²)`-eigenvector with
    eigenvalue `λ_p` for every prime `p` (2 included) iff `c(tf²) = c(t)ρ_t(f)` on every fundamental class; any
    values on the fundamental classes extend uniquely. So the joint eigenspaces on coefficient functions are
    parametrised by the fundamental classes.
  - The kernel `Θ(τ, z) = Σ_Q W(Q) Q̄(z, 1)^λ G(Δ_Q, Q_z)`, summed over integral binary forms, satisfies
    `Θ(γz) = (rz + s)^{2λ} Θ(z)` for every `SL₂(ℤ)`-invariant weight `W` (a reindexing, using
    `|Q(z, 1)|² = y²(Q_z² + Δ)` and `(γQ)_{γz} = Q_z`); so does every integral `∫_F H(τ)Θ_τ(z) dμ`.
  - Siegel's majorant `Δ + 2Q_z² = L₁² + L₂² + Q_z²` bounds `a² + b² + c²` with an explicit constant, and Niwa's
    kernel (profile `e(uΔ/4)e^{−πv(Δ + 2r²)/2}`) converges absolutely.
  - For a `T(p²)`-eigenvector `c` with `c(0) ≠ 0` (Cohen's line), each lift `n ↦ A_t(n)` is the `q`-expansion of
    `c(t)·(−B_{2k−2}/2(2k − 2))·E_{2k−2} ∈ M_{2k−2}(SL₂(ℤ))`.
- **Classical link.** Shimura (1973); Niwa (1975) and Shintani (1975) for the theta kernel; Kohnen (1980) for the
  plus space; Siegel's majorant for an indefinite lattice of signature `(2, 1)`; Cohen (1975) and Kohnen for the
  Eisenstein line `[memory]`. Our links: the eigen/ray equivalence on coefficient functions, and the `z`-side
  modularity as a reindexing. No novelty is claimed.
- **Construction sheet (open).** (1) The `τ`-side: `v^{1/2}Θ` modular of weight `k − ½` on `Γ₀(4)` in the plus
  space, by Poisson summation; the cheaper route is Borcherds' Theorem 5.2, Poisson in one `U`-coordinate, leaving
  a one-variable Gaussian identity (Mathlib has 1-D Poisson and `fourierIntegral_gaussian_pi`). (2) Convergence
  locally uniform in `(τ, z)` and the integral over `Γ₀(4)\ℍ`. (3) Unfolding at level 4 (extend
  `RankinSelberg/Unfolding.lean`, `CosetSum.lean`) and the coefficients `A_t(n)` through `shimuraLift_eq`; the
  untwisted kernel is expected to realise `t = 4`, other classes through TauCeti's `genusChar`.
- **Could parallel.** Fibre: one lattice of signature `(2, 1)` (binary forms, `A₁ ⊕ U`) carries both weights, `2k − 2`
  in `z` by reindexing and `k − ½` in `τ` by Poisson; the `z`-side costs nothing.


### 1.152 The `ℚ(ζ₁₂)` table in Lean: Hodge = Tate for `E_i × E_ρ` (rank 2 over `ℚ` and over `ℚ(ζ₁₂)`), the Galois twin `σ([α]) = [σα]`, and `End(E_ρ) = ℤ[ρ]` in characteristic 0 (8 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/HodgeRho/{CrossTerm, MixedRho, EisensteinGalois, EisensteinEnd}.lean`,
  on 1.145 and S67's `Zeta12/`. Main names: `bell_crossFun_mul`, `crossFun_prime`, `bell_h2MixedFun_mul`,
  `hasPoleOfOrder_LH2Mixed`, `hasPoleOfOrder_LH2MixedTwelve`, `galoisActMixed_mul`, `finrank_etaleInvMixed`,
  `tate_hom_eq_zero_of_cm`, `tate_EiErho_rat_etale`, `tate_EiErho_twelve_etale`, **`zeta12_tate_table`**,
  **`eisCM_map`**, `eisHom_map_galois`, `diffConstHom_injective`, `exists_eisInt_of_quadratic`,
  **`eisHomEquiv : ℤ[ρ] ≃+* End(E_ρ)`**.
- **Statement.**
  - The cross term `L(H¹(E_i) ⊗ H¹(E_ρ), s)` as an arithmetic function: its Bell series inverts S67's
    `mixedTensorCharPoly` at `p ≥ 5`, it is `1` at 2 and 3, and `c(p) = a_p b_p`, zero unless `p ≡ 1 (mod 12)`;
    `h2MixedFun = id ⋆ id ⋆ crossFun` inverts S67's `h2Mixed`.
  - The étale side: `ℤ_ℓ × ℤ_ℓ × Hom(T_ℓE_i, T_ℓE_ρ)` with `φ ↦ ρ_ρ(σ) ∘ φ ∘ ρ_i(σ)⁻¹`; the invariants have rank 2
    over every field, because a map with `φ ∘ T[i] = T[β] ∘ φ` (`β ∈ ℤ[ρ]`) is zero (`β² + 1 ≠ 0`, the norm trick).
  - The table: over `ℚ` / `ℚ(ζ₁₂)` the ranks are `E_i²` 3/4, `E_ρ²` 3/4, `E_i × E_ρ` 2/2, each equal to the pole
    order at `s = 2` of the matching `L`-function, over `ℚ` and over the field the cycles are defined on.
  - Galois: `(eisCM_ζ α).map f = eisCM_{fζ} α`, so `σ([α]_ζ) = [α]_{σζ}`, which is `[α]` or `[ᾱ]`.
  - `End(E_ρ) = ℤ[ρ]`: `f^*ω = c(f)ω` gives an injective ring map `End(E) → K` in characteristic 0, `c([ρ]) = ζ`,
    and an element `γ` with `γ` and `γ + ζ` integral over `ℤ` lies in `ℤ[ζ]`.
- **Named input.** `ContinuesToTwo crossFunC`: a continuation of `Σ c(n)n^{−s}` from `Re s > 2`, continuous at 2 and
  nonzero there. True: by Mackey the cross term is induced from a Hecke character of `ℚ(ζ₁₂)` (equivalently the
  Rankin–Selberg `L(f₃₂ ⊗ f₂₇, s)`), and Hecke L-functions continue and do not vanish on the edge. It carries the
  analytic content (non-vanishing on the edge); the rank 2 is computed without it. Witness of the shape:
  `continuesToTwo_cRho`, proved for the weight-3 factor of `E_ρ × E_ρ`. Not yet proved: `LSeriesSummable crossFunC`
  on `Re s > 2`, hence the identity `LSeries h2MixedFun = ζ(s − 1)²·LSeries crossFun`.
- **Classical link.** Deuring; Silverman, *AEC* III.9–10 and VI.5.5 (`End = ℤ[ρ]` for `j = 0` in characteristic 0,
  reached through the differential constant read algebraically), II.2.2 (`σ([α]) = [σα]`); Tate's conjecture for
  `E_i × E_ρ` (here conditional on the named input); Mackey's induction for the cross term, used as a shape
  `[memory]`. No novelty is claimed.
- **Could parallel.** Fibre: two CM fields that meet only in `ℚ` leave `Hom(E_i, E_ρ) = 0`, so the cross term adds
  no cycles and its `L`-function no pole: the table's off-diagonal entry is 2, the two "product" classes.
### 1.153 The inviscid Galerkin flow preserves Lebesgue measure and Kraichnan's absolute equilibria; the viscous Galerkin flows have Leray–Hopf weak limits in Fourier variables (8 Dec 2026)

- **Status.** Lean, standard axioms. Files `S73/GalerkinLiouville.lean` (commit `f5a7327`),
  `S73/LerayHopfBounds.lean` (`ea1dcb7`) and `S73/LerayHopf.lean` (`214d0f0`); S73-PLAN §18.
  Main results:
  - `hasDerivAt_det`, `fderiv_F_apply_self`, `trace_fderiv_gA`, `det_fderiv_flowMap`,
    `measurePreserving_flowMap`, `Hel_flowMap_inviscid`, `measurePreserving_absEquilibrium`;
  - `ebound_approx`, `integral_diss_le`, `norm_approx_sub_le`, `norm_nonlin_sub_head_le`;
  - `summable_trm`, `exists_subseq`, `IsLimit.energy`, `IsLimit.tendsto_integral_nonlin`,
    `IsLimit.weak`, `exists_lerayHopf`.
- **Statement.**
  - On a symmetric set of nonzero modes, the velocity of mode `k` does not depend on the modes
    `±k` (Lee's observation). So the truncated Euler field has trace-free derivative on `V(S)`,
    every time-`t` map has Jacobian `1`, and every Haar measure of `V(S)` is invariant. With
    energy and helicity conserved, every density `e^{−αE − βH}` is invariant too.
  - For `ν > 0` and real divergence-free data with zero mean and finite energy, a subsequence of
    the Galerkin approximants on the lattice balls converges, mode by mode at every `t ≥ 0`, to a
    Leray–Hopf weak solution: continuous modes, the energy inequality on every finite set of
    modes, an absolutely convergent nonlinearity `B_k`, and the weak form of each mode
    `û_k(t) = û_k(0) − P_k∫₀ᵗ B_k − ν|k|²∫₀ᵗ û_k`.
- **Classical link.** Our links reached the following classical results:
  - Liouville's theorem for truncated Euler (Lee 1952, Hopf 1952), through Jacobi's formula and
    the change of variables, as in the corpus's Siegel invariant measure;
  - Kraichnan's absolute equilibria (1973);
  - global weak solutions with the energy inequality (Leray 1934, Hopf 1951), in the
    Fourier–Galerkin form of Constantin–Foias, with compactness by Tychonoff on `ℤ³ × ℚ` and
    equicontinuity.
  No novelty is claimed.
- **Could parallel.**
  - Fibre: the energy. It fixes the spheres and the Gibbs densities of the inviscid flow, and its
    dissipation integral makes the tails of `B_k` uniformly small in the viscous limit.
  - Triangular Jacobians: Lee's observation is the mode-by-mode form of the shear in
    `Haberland/ShearGreen.lean` (a coordinate that does not depend on itself), and the change of
    variables is the one in `Siegel/InvariantMeasure.lean`.
  - Next (not agreed): weak–strong uniqueness in Fourier variables; the absolute equilibria as
    finite measures with Kraichnan's spectra.

### 1.154 BSD's rank clause for 389a1 (analytic rank 2 = algebraic rank 2) given modularity: `L″(f, 1)` as a rapidly convergent series, certified positive; and `L′(37a1, 1)` exactly (8 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/BSDLadder/{Rank389Factor, Rank389Integrals, Rank389Mellin,
  Rank389Clause}.lean` and `scripts/numerics/l389_calibrate.py`, on 1.149 and S51/S52's 389a1 files. Main names:
  `levelFactor_one`, `deriv_deriv_L_one_of_eq_zero`, **`deriv_L_newform37`**, `K_le_tangent`, `le_K_chords`,
  **`deriv_deriv_Λ_eq_series`**, `analyticRank_eq_two_of_series`, `a389_389`, `abs_LFunction_le_sq`,
  **`series389_ge`**, `modularity389`, `coeff_eq_of_traces`, **`analyticOrderNatAt_eq_finrank_389a1`**,
  `analyticOrderNatAt_eq_finrank_389a1_of_traces`.
- **Statement.**
  - `L = Λ_N·h_N` with `h_N(1) = 2π/√N`; when `Λ_N(1) = Λ_N′(1) = 0`, `L″(f, 1) = (2π/√N)Λ_N″(1)`.
    For level 37, `L′(f₃₇, 1) = 2(2π/√37)S₃₇` exactly, and it is positive.
  - For any `f : Newform 389 2` with trivial character, `a₃₈₉ = 1` (Fricke sign `−1`, so `ψ(1/t) = t²ψ(t)`) and
    real coefficients `|c_m| ≤ m²`: `Λ″(1) = 2Σ c_m K(2πm/√389)`, `K(y) = ∫₁^∞ log²t·e^{−yt}dt`, with tangent and
    chord bounds on `K`. If moreover `a₂ = −2` and the series is nonzero, the analytic rank is 2 (order `≥ 2` from S52).
  - For the curve `y² + y = x³ + x² − 2x`: `a₃₈₉(E) = 1` (split node), `|a_n(E)| ≤ n²` (Hasse with the bad Euler
    factor), and `Σ a_m(E) K(m·2π/√389) ≥ 0.44` unconditionally (true value about 2.3835).
  - Given `Modularity389` (now reduced to `a_m(f) = a_m(E)` for all `m`) or `Traces389 f`: analytic rank 2,
    `Re L″(f, 1) ≥ 0.28`, and for any continuation `F` of `L(E, s)`, `ord_{s=1}F = rank E(ℚ) = 2`.
- **Named inputs.** `Modularity389` (S52, existing) and `Traces389 f` (new): `a_p(f)` is the Frobenius trace of
  `E mod p` for every prime `p`. True (Wiles; Breuil–Conrad–Diamond–Taylor; Cremona's tables); neither contains the
  conclusion. No witness yet: it needs a `Newform 389 2`, see the construction sheet.
- **Update (14 Dec 2026).** No input remains: `coeffs389` (to `q⁶⁵⁰`), `traces389`, `coeff_eq_LFunction_389a1` and `analyticOrderNatAt_eq_two_389a1` are theorems (`BSDLadder/Coeffs389/Proof.lean`; entry 1.255).
- **Classical link.** The rapidly convergent series for `L^{(r)}(1)` (Buhler–Gross–Zagier 1985; Cremona, *Algorithms*,
  §2.13); BSD's rank clause for 389a1 given modularity. Our links: the Fricke sign from TauCeti giving the
  functional equation of `ψ`, the second-derivative extension of 1.149's `L′` method, and the certified lower bound
  by exact rational arithmetic on `K`. No novelty is claimed.
- **Construction sheet (the newform at 389).** The quaternion algebra ramified at `{389, ∞}`, a maximal order and its
  33 right ideal classes; their norm forms give theta series in `M₂(Γ₀(389))`; Brandt matrices `B(n)`; the rational
  `a₂ = −2` eigenvector of `B(2)` gives `f`. Missing: theta transformation for these quaternary lattices; exact Gram
  matrices (Pizer 1980); Sturm checks to `p ≤ 61`; `EigenformAwayFromLevel.ofForallPrime` as at 37; `Traces389` for all
  `p` (Eichler–Shimura, or Faltings–Serre–Livné at finitely many primes), the real remaining input.
- **Could parallel.** Fibre: one Mellin kernel per derivative order; rank `r` costs `log^r`, and the sign of the
  Fricke involution chooses which derivative is the first nonzero one.

### 1.155 The comparison input of 1.150 is satisfiable in both directions, and the peu ramifié extension (`j = 1`) on the crystalline period is the Kummer class of the unit `1 + pk`, with `c = −k` (8 Dec 2026)

- **Status.** Lean, standard axioms, no new cited inputs. `TauTrack/FontaineLaffaille/{RankTwoWitness,
  RankTwoKummer}.lean`, on 1.148 and 1.150. Main names: `exists_matrix_rep`, **`exists_flComparison_extModule`**,
  **`exists_not_resSplit_extModule`**, **`exists_resSplit_extModule`**, `extFst_ker`, `tlog`, `galWild_tlog`,
  `tlog_sol`, `natCast_eq_of_norm_le`, `tlog_mul_zeta_pow`, **`exists_kummer_extModule`**.
- **Statement.**
  - Witnesses: over `O = 𝔽_p[[X]]` (a DVR whose residue field is `𝔽_p` through the constants), a monoid acting on an
    `𝔽_p`-plane and stabilising a line has a matrix form `σ : G →* M₂(O)`, lower-left entry divisible by `X`, with an
    equivariant basis. Applied to `T*(M)` with `κ = id`: for `c ≠ 0` every hypothesis of
    `not_resSplit_of_flComparison` holds and `¬ ResSplit σ`; for `c = 0` (the projection onto `M_0(u₀)` meets
    FLSplit's hypotheses) every hypothesis of `resSplit_of_flComparison` holds and `ResSplit σ`. Neither theorem is
    vacuous.
  - Kummer (`p` odd, `ζ` a primitive `p`-th root of unity, `β^p = 1 + pk`, `k ∈ ℤ`): the truncated logarithm
    `ℓ(x) = Σ_{i<p} (−1)^{i+1}xⁱ/i` on `O/p` commutes with `G_{ℚ_p}`, and `ℓ(β − 1) = ϖz` with `−z^p = −k + ℓ(β − 1)`,
    which is the equation of `M(1, 1, 1, c)` at `c = −k`. With `g = ℓ(ζ − 1) ≠ 0` in `T*(M₁(1))`,
    `ℓ(ζ^bβ − 1) = ℓ(β − 1) + b·ℓ(ζ − 1)` (a valuation argument modulo `(ζ − 1)𝔪`), so `σf_β = f_β + b·g` whenever
    `σβ = ζ^bβ`, and `σg = a·g` whenever `σζ = ζ^a`: the extension class of `T*(M)` is the Kummer cocycle of `1 + pk`.
- **Classical link.** Serre (1987), §2.4: peu ramifié classes are Kummer classes of units `[memory]`; Fontaine–Laffaille
  (1982). Our links: the truncated logarithm with the congruences `C(p − 1, i) ≡ (−1)^i`, `C(p, i + 1)/p ≡ (−1)^i/(i + 1)`,
  and the count `#T*(M₁(1)) = p` that pins the Kummer multiple. No novelty is claimed.
- **Not done.** Dévissage for general `E` of length two; existence of `β` stated as a lemma (it is assumed);
  Kummer theory `H¹(μ_p) ≅ ℚ_p^×/p` as an isomorphism (here the explicit cocycle equality).
- **Could parallel.** Fibre: the logarithm truncated at `p` is the Fontaine–Laffaille period map in weight one; the
  class `c` is `−k`, the first `p`-adic digit of `(β^p − 1)/p`.

### 1.156 Szpiro through the height: Szpiro ratios of the ladder curves in Tate's-algorithm conductors, Silverman's formula for the Faltings height, Frey's height conjecture ⇒ Szpiro, Zagier's degree formula at level 11, and Deligne's minimum at `j = 0` (8 Dec 2026)

- **Status.** Lean, standard axioms, two named inputs (below). `TauTrack/Szpiro/{Ratios, ModularDegree11,
  FaltingsHeight}.lean`; scripts `scripts/numerics/szpiro_{level11_lattice, faltings_height, frey_calibration}.py`.
  Main names: `algorithmicSzpiroRatio_eq_log_div_log_radical`, **`algorithmicSzpiroRatio_E11Q`** (`= 5`),
  `algorithmicSzpiroRatio_E27Q`, `_E37Q`, `_E389Q`, `_E5077Q` (`= 1`), `absNorm_minimalDiscriminantIdeal_le_pow_five`,
  `covolume_periodLatticeℤ`, `tendsto_LSeries_symSq11_covolume`, `zagier_degree_E11C`, `archimedeanTerm_smul`,
  `archimedeanTerm_ρ`, **`faltingsHeightℂ_eq`**, `stableFaltingsHeight_eq_of_j_eq`, `exists_le_stableFaltingsHeight`,
  **`algorithmicSzpiroConjecture_of_freyHeightConjecture`**, `stableFaltingsHeight_E27Q_eq`,
  `zagier_degree_faltingsHeight_E11Q`, `im_pow_six_mul_norm_discriminant_le`, **`stableFaltingsHeight_E27Q_le`**.
- **Statement.**
  - Ratios in TauCeti's `algorithmicSzpiroRatio`: for a global-minimal semistable equation over `ℤ`,
    `σ = log|Δ|/log rad|Δ|`; `σ(11a1) = 5` (`Δ = −11⁵`); `σ = 1` for 37a1, 389a1, 5077a1 and for 27a3 (additive at 3:
    Tate's algorithm gives type II and conductor exponent 3, `N = 27 = |Δ_min|`).
  - The height, normalised as `h = −½ log covol(Λ_E)` for the Néron lattice: `y⁶|Δ(τ)| = (y|η|⁴)⁶` is
    `SL₂(ℤ)`-invariant and bounded on `ℍ`, and for every `τ` with `j(τ) = j(E)`,
    `h(E) = (1/12) log|Δ_E| − (1/12) log(y⁶|Δ(τ)|) − log 2π`; the stable height depends only on `j` and is bounded
    below over `ℚ`. Hence Frey's height conjecture, stated as `h(E) ≤ (½ + ε) log N + C`, implies TauCeti's
    `AlgorithmicSzpiroConjecture`.
  - Values: at `j = 0`, `h_st = −½ log(3Γ(1/3)⁶/(32π⁴)) − log 2π` (≈ `−1.32112`; plus `½ log π` it is Deligne's
    `−0.74875…`), from the corpus's Chowla–Selberg `η(ρ)`. At level 11, unconditionally, the covolume of the period
    lattice of `f₁₁` is `⟨f, f⟩` and `L(Sym² f, s) → 8π³ covol/11` as `s → 2⁺`.
  - Under `ModularParametrization11`: `Area(11a1) = 4π²⟨f, f⟩`, `deg φ = 1` (Zagier's formula), `4π²⟨f, f⟩e^{2h} = 1`,
    and `L(Sym² f, 2) = (2π/11)e^{−2h(11a1)}`.
  - Under `EpsteinMinimalAtRho`: `y⁶|Δ|` attains its maximum `(3Γ(1/3)⁶/(32π⁴))⁶` at `ρ`, and `h_st(27a3) ≤ h_st(E)`
    for every `E/ℚ` (Deligne's minimum).
- **Named inputs.** `ModularParametrization11`: the period lattice of 11a1 is `2πi` times the lattice of periods of
  `f₁₁` (true: `X₀(11) = 11a1`, degree 1, Manin constant 1; Edixhoven, Cremona); it mentions no `⟨f, f⟩` and no
  `L`-value; witness `szpiro_level11_lattice.py` (an integer change of basis of determinant `−1`). `EpsteinMinimalAtRho`:
  the Epstein zeta of the unit-covolume lattice is smallest at `ρ` for every `s > 1` (true: Rankin 1953, Cassels 1959,
  Ennola and Diananda 1964; Montgomery 1988 for theta); it mentions no `Δ`, `η` or height; witness
  `szpiro_faltings_height.py` on a grid of the fundamental domain. `FreyHeightConjecture` is a conjecture and appears
  only as the hypothesis of an implication.
- **Calibration.** Reyssat's triple `2 + 3¹⁰·109 = 23⁵` (quality ≈ 1.6299): its Frey curves have `N = 240672` and
  `5.39 < σ < 5.40`, checked as exact integer inequalities.
- **Classical link.** Szpiro (1990); Oesterlé (1988); Frey (1989); Zagier, *Modular parametrizations* (1985); Silverman
  (1986); Deligne, Bourbaki 616 (1984); Chowla–Selberg (1967); Rankin, Cassels, Ennola, Diananda. Our links: the
  corpus's bilinear relation at level 11 read as a lattice covolume (giving Zagier's formula and
  `L(Sym² f, 2) = 2π·Area/11`); TauCeti's uniformisation with our covolume lemma (Silverman's formula); the corpus's
  `η(ρ)` (Deligne's constant); TauCeti's Kronecker limit formula (the maximum at `ρ` from Epstein minimality).
  No novelty is claimed; Szpiro's conjecture itself is open and is not approached.
- **Open.** Discharge `EpsteinMinimalAtRho` (Montgomery's `θ(ρ, t) ≤ θ(τ, t)` then Mellin, or Cassels/Ennola; the
  corpus has the critical point at `ρ` for every `s` and the `s → ∞` limit, Hermite's systole); Eichler–Shimura at
  level 11 for `ModularParametrization11`.
- **Could parallel.** Fibre: the archimedean term of the height is TauCeti's `logPeriod`, the same `y|η|⁴` as the
  S44/S45 systole and the eta–zeta ladder: Deligne's minimum at `j = 0` is the systole's maximum at `ρ`, seen at
  `s = 1` instead of `s = ∞`.

### 1.157 The cross term of `E_i × E_ρ` converges on `Re s > 2` and has no zero there; its edge input shrinks to Hecke cancellation for one character `Ψ₀` of `ℚ(ζ₁₂)`; `End(E_i) = ℤ[i]` and `Hom(E_i, E_ρ) = 0` as morphisms (8 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/HodgeRho/{CrossSummable, CrossEdge, GaussEnd}.lean`, on 1.152 and S69.
  Main names: `exists_crossRoots`, `abs_crossFun_le`, **`crossFunC_summable`**, **`LSeries_h2MixedFun`**,
  `LSeries_crossFunC_ne_zero`, `HeckeCancelling`, `HeckeCancelling.ne_zero`, `HeckeCancelling.toContinuesToTwo`,
  `CrossHeckeInput`, **`hasPoleOfOrder_LH2Mixed_cross`**, `heckeCancelling_rayClass`, `exists_gaussInt_of_quadratic`,
  **`gaussHomEquiv`**, `diffConst₂_dual_comp_self`, **`hom_eq_zero_of_gauss_eis`**, `hom_curve32_curve27_eq_zero`.
- **Statement.**
  - Over `ℂ`, `det(1 − X·Frob_p | H¹ ⊗ H¹) = ∏(1 − r_jX)` with `|r_j| = p` (Hasse for both curves), so
    `|c(n)| ≤ (id ⋆ id ⋆ id ⋆ id)(n)`: the cross series converges absolutely on `Re s > 2`, has no zero there, and
    `L(H²(E_i × E_ρ), s) = ζ(s − 1)²·L_cross(s)` on `Re s > 2`, joining 1.152's pole statement to the Euler product.
  - The edge: S69's `ψ` is not the cross term (different infinity type: `ψ(𝔓)²/p` is not integral at `σ₅(π)`); by
    Mackey the cross term is one primitive Hecke `L`-function `L(Ψ₀)` over `ℚ(ζ₁₂)`. The input `ContinuesToTwo` of
    1.152 now follows from `HeckeCancelling`: a unitary ideal weight with the right coefficients and partial-sum
    cancellation for `w` and `w²` (TauCeti's `HasCancellation`), giving holomorphy on `Re s > 2 − 1/[K : ℚ]` and
    non-vanishing on `Re s ≥ 2` by the 3-4-1 argument.
  - Gaussian twin: `End(W) ≅ ℤ[i]` for any short-form curve with `a₆ = 0` over a characteristic-0 field containing
    `i` (the differential constant, `N = w² + 4`, a parity step); `c(f̂)c(f) = deg f`; and `Hom(E_i, E_ρ) = 0`
    (`f ∘ [i] ∘ f̂` would have constant `i·deg f ∈ ℤ[ζ₃]`), so `Hom(32a, 27a3) = 0` over every field of
    characteristic 0.
- **Named input.** `CrossHeckeInput := HeckeCancelling ℚ(ζ₁₂) crossFunC`, replacing 1.152's `ContinuesToTwo`. True:
  Mackey's formula for the coefficients, Landau's bound `O(x^{3/5})` for Hecke characters of infinite order (better
  than the `O(x^{3/4})` required). It does not contain the conclusion. Witness of shape: `heckeCancelling_rayClass`
  (any ray class character `η` with `η, η² ≠ 1`, from TauCeti's cancellation theorem).
- **Classical link.** Hasse; Mackey induction; Hecke (1918, 1920) and Landau for Hecke `L`-functions; the 3-4-1
  inequality (de la Vallée Poussin, Mertens); Deuring and Silverman *AEC* III.6 (`c(f̂)c(f) = deg f`) `[memory]`.
  Our links: the differential constant (1.152) carried to `Hom` and to the Gaussian curve; the comparison that rules
  out S69's `ψ`. No novelty is claimed.
- **Open.** Build `Ψ₀` as a `UnitaryIdealWeight` on `𝓞(ℚ(ζ₁₂))` with the coefficient identity (S69's `PsiIdeal`,
  `PsiPrimes`, `HeckeSplit` as templates; the CM formulas for `a_p(32a)`, `a_p(27a)`); the two cancellation bounds
  for `Ψ₀`, `Ψ₀²` (lattice sums with a harmonic weight over a fundamental domain for the unit `2 + √3`).
- **Could parallel.** Fibre: one differential constant `c : Hom → K` decides both `End = ℤ[CM]` and `Hom = 0` between
  CM fields that meet only in `ℚ`.

### 1.158 Fontaine–Laffaille dévissage in length two: `#T*(E) = p²` and `T*` exact for every strict extension of rank-one modules, the rank-two modules classified, and the Kummer map `k ↦ [1 + pk]` additive with kernel `pℤ` (8 Dec 2026)

- **Status.** Lean, standard axioms, no cited inputs. `TauTrack/FontaineLaffaille/{RankTwoKummerAll, RankTwoDevissage,
  RankTwoKummerClass}.lean`, on 1.148, 1.150 and 1.155. Main names: `exists_pow_eq_one_add_mul`,
  **`exists_kummer_extModule_all`**, `IsStrictExact`, `isStrictExact_ext`, `IsStrictExact.exists_lift`,
  `IsStrictExact.mem_fil_parts`, `IsStrictExact.homEquiv`, **`IsStrictExact.nat_card_hom_cris`**,
  `IsStrictExact.comp_injective`, `IsStrictExact.comp_eq_zero_iff`, **`IsStrictExact.exists_comp_eq_cris`**,
  `IsStrictExact.exists_section_of_lt`, `IsStrictExact.exists_section_of_eq`,
  **`IsStrictExact.exists_section_iff_of_lt`**, `IsStrictExact.isoExtModule`, `IsKummerCocycle.apply_mul`,
  `exists_pow_eq_one_add_p_sq`, **`isKummerCoboundary_add`**, **`isKummerCoboundary_iff_dvd`**,
  `isKummerCoboundary_iff_eq_zero`.
- **Statement.**
  - Kummer without hypotheses: for every `c ∈ 𝔽_p` there are `ζ`, `β`, `k` with `−k ≡ c`, `β^p = 1 + pk`, and the
    morphisms of 1.155; every `σ` has exponents `a`, `b` with `σζ = ζ^a`, `σβ = ζ^bβ`, `σg = a·g`, `σf = f + b·(π ≫ g)`.
  - Dévissage: for `0 → M_a(u) → E → M_b(u′) → 0` exact on every `Fil^i` (`IsStrictExact`; the models satisfy it), a
    lift `e₂ ∈ Fil^b E` with `φ_b e₂ = ι(c) + u′e₂` gives `Fil^i E = Fil^i(ι(A)) ⊕ Fil^i(W e₂)` and, for any target `X`,
    `Hom(E, X) ≃ {(g, y) : y ∈ Fil^b X, φ_b y = c·g(1) + u′y}`. For jumps `a, b ≤ p − 2` and `u, u′ ≠ 0`, in either
    order, `#T*(E) = p²` and `0 → T*(M_b) → T*(E) → T*(M_a) → 0` is exact (restriction is onto).
  - Classification: if `b < a`, `E` splits; if `a = b` and `u′ − u` is a unit, `E` splits; if `a < b`, `E` splits iff
    `c = 0`; for `a = 0 < b = j`, `E ≅ extModule j u u′ c`.
  - Kummer classes: with `σζ = ζ^{χ(σ)}` and `σβ = ζ^{b(σ)}β`, `b(στ) = b(σ) + χ(σ)b(τ)`; the classes of `1 + pk`,
    `1 + pk′`, `1 + p(k + k′)` add up to a coboundary; the class of `1 + pk` is a coboundary iff `p ∣ k` (Hensel for
    `1 + p²z`, and `γ^p = 1 + pk` in `ℤ_p` forces `p ∣ k`), i.e. iff the FL class `c` is `0`.
- **Classical link.** Fontaine–Laffaille (1982): `T*` exact on weights `[0, p − 2]`, and the Ext groups of rank-one
  objects; Kummer theory for `ℚ_p^×/p` (Serre, *Corps locaux*) `[memory]`. Our links: dévissage by the explicit lift
  and the splitting of the filtration; the classification read off from where the lift can sit; Hensel through
  Mathlib's `hensels_lemma`. No novelty is claimed.
- **Not done.** `H¹` as a quotient group (here cocycles modulo coboundaries, as relations); the line `{[1 + pk]}` as
  all of the unit part of `H¹`; non-splitting for `a = b`, `u = u′`, `c ≠ 0`.
- **Could parallel.** Fibre: the order of the two jumps decides everything: below, the extension splits; above, it
  is classified by one number `c`, which on the Galois side is the first digit of a Kummer unit.

### 1.159 Montgomery's minimal theta at `ρ` in the cusp `Im τ ≥ 3/2`, unconditionally; Epstein minimality, the maximum of `y⁶|Δ|` and Deligne's minimum reduced to Montgomery's two monotonicity lemmas on a compact piece (8 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Szpiro/Montgomery.lean` and `scripts/numerics/szpiro_montgomery_theta.py`,
  on 1.156 and the corpus's Rankin–Selberg Mellin identity (`RankinSelberg.lintegral_rpow_mul_epsteinTheta`). Main
  names: `epsteinZeta_eq_realEisenstein`, **`realEisenstein_le_of_epsteinTheta_le`**,
  `epsteinMinimalAtRho_of_montgomeryThetaMinimal`, `epsteinTheta_le_of_one_le`, `montgomeryThetaMinimal_of_fd`,
  `epsteinTheta_rho_two_le`, **`epsteinTheta_rho_le_of_three_halves_le_im`**,
  `realEisenstein_rho_le_of_three_halves_le_im`, `im_pow_six_mul_norm_discriminant_le_of_three_halves_le_im`,
  `montgomeryCompact_of_steps`, **`stableFaltingsHeight_E27Q_le_of_steps`**.
- **Statement.**
  - Mellin bridge: TauCeti's `epsteinZeta` is the corpus's `E*`, and `Θ_z(t) ≤ Θ_w(t)` for all `t > 0` gives
    `E*(z, s) ≤ E*(w, s)` for `s > 1`. Reductions: `t ≥ 1` by Jacobi inversion, `τ` in the fundamental domain by
    `SL₂(ℤ)`, `Re τ ≥ 0` by `τ ↦ −τ̄`.
  - The hexagonal form `c² − cd + d²` never takes the value 2 and takes 1 exactly on the six units, so
    `Θ_ρ(t) ≤ 1 + 6e^{−2πt/√3} + e^{−3πt/√3}Θ_ρ(t/2)` and `Θ_ρ(2) ≤ 21/20`; with `1 + 2e^{−πt/Im τ} ≤ Θ_τ(t)` this
    proves `Θ_ρ(t) ≤ Θ_τ(t)` for every `t > 0` when `Im τ ≥ 3/2`, hence Epstein minimality there and
    `y⁶|Δ(τ)| ≤ (3Γ(1/3)⁶/(32π⁴))⁶` on every orbit meeting the cusp.
  - The rest of the fundamental domain: `EpsteinMinimalAtRho` and Deligne's minimum `h_st(27a3) ≤ h_st(E)` follow
    from `ThetaReToHalf` (`Θ_{x+iy}` nonincreasing to `x = ½`) and `ThetaHalfLineMinimal` (`Θ_ρ ≤ Θ_{½+iy}`), both
    for `√3/2 ≤ y < 3/2`, `t ≥ 1`.
- **Named inputs.** `ThetaReToHalf` and `ThetaHalfLineMinimal`, Montgomery's two lemmas (1988) on a compact piece;
  true, they mention no `Δ`, height or Epstein zeta; witness `szpiro_montgomery_theta.py` (6720 grid points, both
  monotonicities; inequality assertions only). They replace 1.156's `EpsteinMinimalAtRho`.
- **Classical link.** Montgomery, *Minimal theta functions* (1988); Rankin (1953), Cassels (1959), Ennola and Diananda
  (1964); Kronecker's first limit formula (TauCeti `tendsto_epsteinZeta_sub`); Deligne (1984). Our links: the corpus's
  Mellin identity for the Epstein theta as the bridge; the hexagonal norm's gap at 2 as the cusp estimate.
  No novelty is claimed.
- **Open.** Montgomery's x-monotonicity from the Jacobi triple product (TauCeti `jacobiTheta_eq_tprod`,
  `hasSum_qTheta_mul_tprod_one_sub_pow`), with quantitative bounds on the factors; the y-monotonicity on `Re τ = ½`,
  where `Θ = θ₃(4ty)θ₃(t/y) + θ₂(4ty)θ₂(t/y)`.
- **Could parallel.** Fibre: the hexagonal lattice's missing norm 2 is the whole cusp estimate; the same gap is why
  `A₂` has the densest packing in the plane (S44's Hermite constant at `s = ∞`).

### 1.160 The `τ`-side of the Shimura kernel by Poisson in one coordinate (Borcherds' Theorem 5.2): the vector-valued theta `(Θ₀, Θ₁)` of the `(2, 1)` lattice has the `S`, `T` and Fricke laws, converges locally uniformly, and plus-space cusp forms have bounded Petersson norm; the untwisted kernel vanishes for even `k`, so the lift needs the genus-character twist (8 Dec 2026)

- **Status.** Lean, standard axioms, no named inputs. `TauTrack/ShimuraKohnen/{KernelParity, KernelPoisson,
  PlusCuspBound}.lean` and `scripts/numerics/shk_theta_lift.py`, on 1.151 and the plus-space files
  (`PlusSpaceConverse`'s `thetaMu0_S`, `thetaMu1_S`). Main names: **`kernel_niwa_one_eq_zero`**, `twistW`,
  `kernel_twistW_add_one`, **`row_poisson`**, `sgTheta_zero`, **`sgTheta_zero_S`**, `sgTheta_one_S`, `sgTheta_zero_T`,
  `sgTheta_one_T`, **`sgTheta_fricke`**, `sgTheta_neg_s`, **`hasSumUniformlyOn_sgTheta`**, `norm_sgTheta_le`,
  `petNorm_smul`, **`exists_bound_normSq_qser`**.
- **Statement.**
  - Parity: for even `k` the untwisted Niwa kernel (`λ = k − 1`) is identically 0; a twist is necessary.
  - Poisson in the coordinate `c` (Mathlib's `Complex.tsum_exp_neg_quadratic`) turns the generating theta
    `Θ_μ(τ, z; s)` (forms with `b ≡ μ mod 2`) into `(y/√v)Σ_{(a,d)} e^{P(a,d)}θ_{1,μ}(τ, ξ(a, d))`, a sum of `A₁`-thetas.
    Reindexing `(a, d) ↦ (−d, a)` gives `Θ₀(−1/τ) = ‖τ‖(−iτ/2)^{1/2}(Θ₀ + Θ₁)(τ)`, the same with `Θ₀ − Θ₁` for `Θ₁`;
    `Θ_μ(τ + 1) = e(μ²/4)Θ_μ(τ)`; the scalar `Θ₀(4τ) + Θ₁(4τ)` has the `τ ↦ −1/(4τ)` law; `Θ` is even in `s`. The series
    converges uniformly on `{Im τ ≥ v₀, Im z ≥ y₀, K(z) ≤ M, ‖s‖ ≤ S}` and is bounded on `Im τ ≥ v₀`.
  - For a plus-space cusp form of even weight `k`, `(|h₀|² + |h₁|²)v^{k−½}` is `SL₂(ℤ)`-invariant, so
    `‖h(τ)‖²v^{k−½}` is bounded.
  - Numerics (calibration): with the genus character for `D = −4` (resp. `−3`) the twisted kernel has the conjugate
    laws with constant 1, and the lift over `F₁` is proportional to each Hecke eigenform at `k = 10, 16` with ratio
    `c(|D|)`: `D = −4` realises `t = 4`.
- **Classical link.** Borcherds, *Automorphic forms with singularities on Grassmannians* (1998), Theorem 5.2 and §7;
  Niwa (1975); Shintani (1975); Kohnen (1980, 1985) for the twist by genus characters `[memory]`. Our links: the
  plus-space theta laws of `PlusSpaceConverse` reused for the `(2, 1)` lattice; the parity obstruction. No novelty
  is claimed.
- **Construction sheet (open).** CS-1, the twist: Poisson in `c ≡ c₀ (mod |D|)` and a Gauss sum in `c₀` (for `D = −4`,
  S69's `gaussSum_chiFour = 2i`, `symplFT_chiWeight`, `hasSum_shift_phase`; for `D = −3`, `i√3`), with `χ_D` on forms
  from TauCeti's `genusChar`. CS-2, the `s^λ` Taylor coefficient. CS-3, integrability over `F₁` for the twisted
  kernel. CS-4, unfolding (Borcherds §7) to `Σ_{d|n} (D/d)d^{k−1}c(|D|n²/d²)`, i.e. `shimuraLift_eq` at `t = |D|`.
- **Could parallel.** Fibre: the plus space is the `μ = 0` component of the Weil representation of `A₁`; Poisson in one
  hyperbolic coordinate of `A₁ ⊕ U` is how the `τ`-side becomes the `A₁` theta laws already in the corpus.

### 1.161 `newform389 : Newform 389 2` from quaternion theta series, and its analytic rank is exactly 2 with no input (8 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/BSDLadder/{Newform389Eichler, Newform389Check, Newform389Lattices,
  Newform389Data, Newform389Brandt, Newform389Blocks1–5, Newform389Shell778, Newform389, Newform389Bound,
  Newform389Rank, Rank389Poly}.lean` (data and block files generated by `scripts/numerics/newform389_lean.py`, which
  re-checks every certificate; `scripts/numerics/genus389.py` computes the order). On 1.149, 1.154, TauCeti's
  `ZLattice.thetaFormGamma0` and S52's `shellCount`. Main names: `eichler_relation`, `Gram389`, `level_lattice`,
  `combCusp`, `brandt_eigen`, `heckeT_cusp389_le`, `cuspForm389_eq_zero_of_coeff`, `eq_smul_f389χ_of_eigen`,
  `f389χ_mem_cuspFormsNew`, **`newform389`**, `qExpansion_newform389_coeff_eq`, **`qExpansion_newform389_coeff_389`**,
  `abs_cθ_le`, `series389θ_ge`, **`analyticRank_newform389`**, `analyticRank_eq_two_of_series_C`,
  `traces389_below_62`, `traces389_at_389`, `analyticOrderNatAt_eq_finrank_389a1_theta`.
- **Statement.**
  - The maximal order of the quaternion algebra ramified at `{389, ∞}` has 22 right ideal classes; their norm forms
    are even quaternary lattices of level 389, whose theta series lie in `M₂(Γ₀(389))` (TauCeti's
    `thetaFormGamma0`, square discriminant so trivial character); a combination with weights summing to 0 is a cusp
    form. Eichler's relation turns `T_p` on theta series into Brandt matrices, checked in 252 small kernel blocks for
    the 18 primes `p ≤ 61`: `f = ½Σ v_k θ_k` satisfies `T_p f = a_p(389a1)f` for `p ≤ 61`.
  - Sturm's bound (66 coefficients) and the Hecke recurrences give multiplicity one, so `f` is a `T_p`-eigenvector
    for every `p`, new, and `newform389 : Newform 389 2` (`EigenformAwayFromLevel.ofForallPrime`, as at 37), with
    `a_m` known for `m ≤ 66` (`a₂ = −2`) and `a₃₈₉ = 1` by a direct shell count (only lattice 0 has vectors of norm 778).
  - Rank: the box bound `r_k(n) ≤ 9n²` gives `|a_m| ≤ 252m²`; the Mellin chain of 1.154 with that constant and
    `Σ a_m K(2πm/√389) ≥ 0.43` gives **`analyticRank newform389 = 2`, unconditionally**.
  - BSD's rank clause for 389a1 (`ord_{s=1} L(E, s) = rank E(ℚ) = 2` for any continuation) given `Traces389 newform389`,
    with witnesses `traces389_below_62` (all 18 primes `p ≤ 61`) and `traces389_at_389`.
- **Named input.** `Traces389 newform389` (Eichler–Shimura for `X₀(389)`, or modularity), for the BSD clause only;
  witnessed at `p ≤ 61` and `p = 389`. The rank of the newform needs no input.
- **Classical link.** Eichler (1955), the basis problem and the commutation relation; Pizer (1980), Brandt matrices;
  Sturm (1987); Buhler–Gross–Zagier (1985), analytic rank 2 for 389a1. Our links: the level-37 route of 1.149
  carried to 389 (TauCeti's lattice theta on `Γ₀(N)`); the constant-`C` Mellin chain, which avoids Hasse/Deligne for
  `f`. No novelty is claimed.
- **Open.** `Traces389` at all `p > 61` (Eichler–Shimura for `X₀(389)`, absent from the libraries); `|a_p| ≤ 2√p` for
  `f` (Deligne/Hasse), no longer needed for the rank.
- **Update (14 Dec 2026).** No input remains: `coeffs389` (to `q⁶⁵⁰`), `traces389`, `coeff_eq_LFunction_389a1` and `analyticOrderNatAt_eq_two_389a1` are theorems (`BSDLadder/Coeffs389/Proof.lean`; entry 1.255).
- **Could parallel.** Fibre: one quaternion order per prime level, its ideal classes as lattices, and Brandt matrices as
  the Hecke algebra: the rank-0 (11), rank-1 (37) and rank-2 (389) rungs now share one construction.

### 1.162 The Shimura kernel twisted by `χ₋₄`: weight `k − ½` of type `ρ*` in `τ` and antiholomorphic weight `2k − 2` in `z`, as the `s^{k−1}` coefficient of an entire theta (8 Dec 2026)

- **Status.** Lean, standard axioms, no named inputs. `TauTrack/ShimuraKohnen/TwistPoisson.lean` and
  `scripts/numerics/shk_twist_poisson.py`, on 1.160. Main names: `chiM4`, `wM4`, `twTheta`, `row_poisson4`,
  **`twTheta_eq`**, **`finite_identity`**, `finite_identity_C`, **`twTheta_S`**, **`twTheta_T`**, `twTerm_zero_zero`,
  `twTheta_neg_s`, `twKer_even_eq_zero`, `differentiable_twTheta`, `twKer`, `twKerV`, **`twKerV_S`**, `twKer_T`,
  `twKer_eq_tsum`, `norm_twKer_le`, `wM4_formT`, `wM4_formS`, **`twKer_smulS`**, `twKer_smulT`.
- **Statement.**
  - The weight: `χ₋₄(Q)` on binary forms `[a, 2β, c]` (`χ₋₄(a)` for `a` odd, else `χ₋₄(c)`), restricted to
    `ac − β² ≡ μ (mod 4)`; it is invariant under `Q ∘ T` and `Q ∘ S` on its support, so it acts as a genus character.
  - Poisson in `c` along `c ≡ c₀ (mod 4)` and a finite Fourier transform in `c₀` give Borcherds' form of the twisted
    theta `T_μ`; a Gauss-sum table over `a, d mod 4` (by `decide`) gives `T_μ(−1/τ, z; s/τ) = ‖τ‖√τ(1 + i)/2·(T₀ + (1 − 2μ)T₁)`
    and `T_μ(τ + 1) = e(−μ/4)T_μ`: type `ρ*` with constant 1. The `(a, d) = (0, 0)` term vanishes (`Σ χ₋₄(c₀) = 0`).
  - `T_μ` is entire and odd in `s`; its `s^λ` coefficient `K` (by `iteratedDeriv`) is
    `Σ_Q W_μ(Q)(Q(z, 1)/y²)^λ e(uΔ/16)e^{−πv(Δ + 2Q_z²)/8}`, nonzero only for odd `λ = k − 1` (even `k`), and `√v·K` has
    weight `k − ½` and type `ρ*` in `τ`; in `z`, `K(τ, −1/z) = z̄^{2λ}K(τ, z)` and `K(τ, z + 1) = K(τ, z)`. `K` is bounded
    on `Im τ ≥ 4v₀`, uniformly in `Re τ`.
- **Classical link.** Kohnen, *Fourier coefficients of modular forms of half-integral weight* (1985), the `D`-th
  Shimura kernel; Borcherds (1998), Theorems 4.1, 5.2, 7.1; Bruinier–Ono §4; Niwa; Shintani; Eichler–Zagier §5
  `[memory]`; Ireland–Rosen ch. 6 (Gauss sums). Our links: S69's `χ₋₄` Gauss sum reused as the finite Fourier
  transform; the parity of 1.160 explained (the twist makes `T_μ` odd in `s`). No novelty is claimed.
- **Construction sheet (open).** CS-3: exponential decay of plus cusp forms at the cusp (the bound of 1.160 is not
  integrable against a bounded kernel), the dictionary `H ↦ (h₀, h₁)`, measurability and `∫_{F₁} v^{−2} < ∞`. CS-4:
  the `SL₂(ℤ)` law termwise and unfolding (Borcherds 7.1), Fubini on the strip, the `u`-integral picking
  `c(4n²/d²)`, the `v`-integral, and the match with `shimuraLift_eq` at `t = 4`, landing in `S_{2k−2}(SL₂(ℤ))`.
- **Could parallel.** Fibre: the twist turns an even theta into an odd one in the auxiliary variable `s`, and the odd
  Taylor coefficients are exactly the even weights `k` the lift needs.

### 1.163 The Hecke character `Ψ₀` of `ℚ(ζ₁₂)` behind the cross term of `E_i × E_ρ`, its local identity at every `p ≥ 5`, and a weighted lattice-point count that reduces Hecke cancellation to Hecke's dictionary between ideals and lattice points (8 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/HodgeRho/{PsiCross, PsiCrossLocal, WeightedCount, PsiCrossCancel,
  PsiCrossDictionary}.lean` and `scripts/numerics/hrho_psi_local.py`, on 1.157 and S69's `PsiIdeal`, `HeckeSplit`.
  Main names: **`psiZero`**, **`localIdentityC`**, `natCast_mul_normCoeff_psiZero_eq`, `crossHeckeInput`,
  **`norm_finsum_mul_sub_integral_le`**, **`exists_norm_finsum_smul_inter_vadd_sub_le`**,
  `norm_idealSummatory_mul_rpow_neg_le`, `LatticeModel`, `LatticeModel.exists_norm_idealSummatory_le`,
  `hasCancellation_psiZero`, `hasCancellation_psiZero_sq`, `setIntegral_eq_zero_of_comp_eq_mul`, `crossWeight`,
  `integral_crossWeight_eq_zero`, `CrossDictionary.toLatticeModel`, **`hasPoleOfOrder_LH2Mixed_of_dictionaries`**.
- **Statement.**
  - `Ψ₀(π) = χ_i(N₁π)χ_ρ(N₂π)` (norms to `ℚ(i)` and `ℚ(ρ)`) is a unitary ideal weight of `ℚ(ζ₁₂)`, and
    `∏_{𝔓|p}(1 − Ψ₀(𝔓)X^f)` is the cross Euler factor at every `p ≥ 5`: four degree-1 primes with values `α_iβ_j`
    when `p ≡ 1 (12)`; two degree-2 primes with values `−pα²`, `−pβ²`, `p²` when `p ≡ 5, 7, 11 (12)`. So
    `n·normCoeff Ψ₀ n = crossFunC n`, and `CrossHeckeInput` (1.157) reduces to the two cancellation bounds.
  - A weighted lattice-point count: if cells `w + F` tile space and `g` is bounded with bounded oscillation across a
    cell, `Σ g` over `X ∩ Λ` approximates `∫_X g / vol F` up to an interior plus a boundary count; for a body `D` with
    Lipschitz-parametrisable frontier and a weight `P` homogeneous of degree `d`, the error is `O(c^{n−1+d})` uniformly
    in the coset, and with `∫_D P = 0` the sum itself is `O(c^{n−1+d})`. Abel summation turns this into
    `HasCancellation` with exponent `(n − 1 + d)/n`.
  - The weight `τ_s(z₁)^k(z₂z̄₂)^j` integrates to zero over Mathlib's fundamental cone cut at norm 1 (a rotation of one
    complex coordinate preserves the cone and the volume), and the frontier is Lipschitz (TauCeti's
    `isLipschitzParametrizable_frontier_normLeOne`). So both cancellation bounds, and the double pole of
    `L(H²(E_i × E_ρ), s)` at `s = 2`, follow from `CrossDictionary` for `Ψ₀` and `Ψ₀²`.
- **Named input.** `CrossDictionary`: the ideal sum `Σ_{N𝔞 ≤ x} Ψ(𝔞)` equals a finite combination of weighted sums of
  `crossWeight` over cosets of a lattice in `x^{1/4}·normLeOne`. True: Hecke's construction (class number one, the
  sum over `α` modulo the 12 roots of unity, `Ψ(α)` as a character mod 12 times the infinity type, `L` the image of
  `12𝒪`). It does not contain its conclusion. Witness of shape: `CrossDictionary.zero`,
  `nonempty_crossDictionary_zero_Kz`.
- **Absence check (8 Dec 2026).** octo ("weighted sum over lattice points", "lattice points error term Lipschitz
  boundary"): unweighted counts only (Mathlib's `ZLattice.covolume.tendsto_card_*`); TauCeti `GeometryOfNumbers/`
  (`LatticePointCount`, `BoundaryCount`): unweighted; `git grep` on morley-smith-formal origin/main: nothing.
- **Classical link.** Hecke (1918, 1920), Größencharaktere and their L-functions; Landau's lattice-point method;
  Mackey induction `[memory]`. Our links: the weighted count built on TauCeti's cells; the mean-zero integral by a
  rotation. No novelty is claimed.
- **Open.** Discharge `CrossDictionary`: (a) class number one (S69's `psiCI_span`); (b) the sum over ideals as `1/12`
  of the sum over integers in the cone (Mathlib's `integerSet` equivalences); (c) `Ψ(α) = χ(α mod 12)·τ(α)²·τσ₅(α)·τσ₇(α)`
  with the embedding matched to the place; (d) the lattice `12𝒪` and its cosets; (e) the scaling `N ≤ x`.
- **Could parallel.** Fibre: a Hecke character of infinite order cancels because its infinity type is a harmonic
  weight on the cone; the same mean-zero rotation is the lattice version of `∫ e^{ikθ}dθ = 0`.

### 1.164 The Shimura lift as an integral: plus cusp forms decay exponentially, the pairing with the twisted kernel is `SL₂(ℤ)`-invariant and integrable, and `Φ(z) = ∫_𝒟 ⟨h, √v K⟩ v^{k} dμ` is a slash-invariant form of weight `2k − 2` (8 Dec 2026)

- **Status.** Lean, standard axioms, no named inputs. `TauTrack/ShimuraKohnen/LiftIntegral.lean`, on 1.160 and 1.162.
  Main names: `norm_qser_le_exp_at`, **`exists_norm_hMu_le_exp`**, `liftDensity`, `liftDensity_T`, `liftDensity_S`,
  **`liftDensity_smul`**, `continuous_twKer`, `exists_bound_liftDensity`, **`integrableOn_liftDensity`**, `shkLift`,
  `shkLift_T`, `shkLift_S`, **`shkLiftSIF`**, `finite_identity_T`, **`twTerm_T`**.
- **Statement.**
  - A `q`-series without constant term is `O(e^{−2π Im τ})` above any height; for a plus cusp form,
    `|h₀|, |h₁| ≤ Ce^{−πv/2}` on `Im τ ≥ v₀` (from the corpus's `q`-series, without Hecke's coefficient bound).
  - `(h₀, h₁)` and `√v·K_μ` carry the same multiplier (`S`: `√τ^{2k−1}(1 + i)/2·[[1, 1], [1, −1]]`; `T`: `diag(1, −i)`),
    so the density `(h₀·conj(√v K₀) + h₁·conj(√v K₁))v^{λ+½}` is invariant under all of `SL₂(ℤ)` (for even `k`),
    continuous, bounded on the fundamental domain and integrable there.
  - `Φ(z) = ∫_𝒟 density`: `Φ(z + 1) = Φ(z)`, `Φ(−1/z) = z^{2k−2}Φ(z)`, so `Φ` is a `SlashInvariantForm` of weight
    `2k − 2` for `SL₂(ℤ)`. Termwise: `twTerm(τ + 1, (a, d)) = e(−μ/4)·twTerm(τ, (a, d + a))`, the second generator law.
- **Classical link.** Shimura (1973), Niwa (1975), Shintani (1975), Kohnen (1985): the lift as a theta integral;
  Eichler–Zagier Theorem 5.4 `[memory]`. No novelty is claimed. Not yet shown: that `Φ` is holomorphic, vanishes at
  `i∞`, is nonzero, or equals `Σ_n Σ_{d|n} χ₋₄(d)d^{k−1}c(4n²/d²)qⁿ`.
- **Construction sheet (open).** The kernel in Borcherds' form at the `s^λ` level; the termwise law for every `γ` and
  the split of `ℤ² ∖ 0` into multiples of primitive pairs (`RankinSelberg/CosetSum.cosetOfPair`); unfolding with
  complex values (domination of `Σ_γ |G(γτ)|`); the `u`-integral picking `c(4n²/d²)`; the `v`-integral (the
  recurrence for `K_{n+½}` is not in `Zeros/BesselK` or TauCeti's `MacdonaldIntegral`, listed 8 Dec 2026); the match
  with `shimuraLift_eq` at `t = 4`, which gives holomorphy and `Φ(i∞) = 0` (Mathlib's `CuspForm.discriminant` as the
  template).
- **Could parallel.** Fibre: the invariant pairing of two vector-valued forms with the same multiplier is the
  integrand of every theta lift; the Petersson inner product is its diagonal case.

### 1.165 Montgomery's second step proved; the lattice inequality at `ρ`; the cusp from `Im τ ≥ 1.31`; Epstein minimality, the maximum of `y⁶|Δ|` and Deligne's minimum now rest on one two-variable inequality `SixTermFar` (8 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Szpiro/MontgomeryLattice.lean` and
  `scripts/numerics/szpiro_montgomery_lattice.py`, on 1.159. Main names: `epsteinTheta_sub_rho_ge`,
  `epsteinTheta_rho_le_of_six`, `cubic_le_exp`, `line_ineq`, `epsteinTheta_rho_le_of_re_eq`,
  **`thetaHalfLineMinimal`**, `montgomeryCompact_of_reToHalf`, **`epsteinTheta_rho_le_of_im_ge`**,
  `montgomeryCompact_of_sixTerm`, `sixTerm_of_one`, `sixTerm_one_near`, `sixTermInequality_of_far`,
  `montgomeryCompact_of_sixTermFar`, **`epsteinMinimalAtRho_of_sixTermFar`**,
  `im_pow_six_mul_norm_discriminant_le_of_sixTermFar`, **`stableFaltingsHeight_E27Q_le_of_sixTermFar`**.
- **Statement.**
  - The lattice inequality at `ρ`: `Θ_τ(t) − Θ_ρ(t)` is bounded below by a sum over the lattice in which the linear
    terms vanish (the six-fold rotation and the reflection of `ℤ[ρ]`), leaving a quadratic remainder; with
    `Θ_ρ(1/4) ≤ 21/5` and `cubic_le_exp` this gives `Θ_ρ(t) ≤ Θ_τ(t)` whenever six explicit exponential terms
    dominate.
  - Montgomery's second step `ThetaHalfLineMinimal` (`Θ_ρ ≤ Θ_{½+iy}`, `√3/2 ≤ y < 3/2`, `t ≥ 1`) is proved, so 1.159's
    second named input is discharged; the cusp is pushed down from `Im τ ≥ 3/2` to `Im τ ≥ 131/100`.
  - Convexity in `t` reduces the six-term inequality to `t = 1`. Near `ρ + 1` it holds by Conway's topograph relation:
    with `b_i` the values of the form at the superbase `(0, 1), (1, 0), (1, −1)` minus `2/√3` and `s = Σ b_i`,
    `Σ b_i² = s²/2 + (2/√3)s`; the quadratic remainder is `(21/40)πt·√3(cosh d(τ, ρ + 1) − 1)`.
- **Named input.** `SixTermFar`: for `0 ≤ x ≤ ½`, `√3/2 ≤ y < 131/100`, `x² + y² ≥ 1` and
  `(1 − x)²/y + y − 2/√3 > 7/20`, `(21/40)(π/y)((y − √3/2)² + (x − ½)²) ≤ 2e^{π(2/√3 − 1/y)} + 2e^{−π(x²/y + y − 2/√3)}
  + 2e^{−π((1 − x)²/y + y − 2/√3)} − 6`. Elementary (exponentials and a quadratic on a compact set at positive distance
  from `ρ + 1`), mentions no theta, Epstein zeta, `Δ` or height; witness `szpiro_montgomery_lattice.py` (smallest ratio
  1.457 at `τ = i`; the domain covered by 85 boxes certified by Taylor lower bounds at the corners). It replaces
  `ThetaReToHalf` (M1) as the route's last input; `ThetaReToHalf` remains an alternative.
- **Classical link.** Montgomery, *Minimal theta functions* (1988), second step; Conway, *The sensual (quadratic)
  form* (1997), the topograph; Rankin–Cassels–Ennola–Diananda; Kronecker's first limit formula; Deligne (1984). Our
  links: the lattice inequality at `ρ` (vanishing linear terms by the units) as a single route that replaces
  Montgomery's first step; the topograph relation as the estimate near `ρ + 1`. No novelty is claimed.
- **Open.** `SixTermFar` in Lean: either the 85 boxes (three Taylor bounds and one quadratic bound each, `norm_num`),
  or the equal-variable route (at fixed `s` the sum `Σ e^{−πb_i}` is least on the arc `|τ| = 1`, leaving one variable).
- **Could parallel.** Fibre: the topograph relation `Σ b² = s²/2 + (2/√3)s` is the hexagonal lattice's Pythagoras;
  the six units kill the linear terms exactly as the `ρ`-action kills odd moments in 1.156's Ratios.

### 1.166 Hecke's dictionary proved for `Ψ₀` and `Ψ₀²` on `ℚ(ζ₁₂)`: `L(H²(E_i × E_ρ), s)` has a pole of order exactly two at `s = 2` with no named input (8 Dec 2026)

- **Status.** Lean, standard axioms, no named inputs. `TauTrack/HodgeRho/{IdealConeSum, PsiCrossCone,
  PsiCrossHecke}.lean` and `scripts/numerics/hrho_psi_cone.py`, on 1.163. Main names:
  **`torsionOrder_mul_idealSummatory_eq_finsum`**, `torsionOrder_Kz`, `scaledLattice`, `mem_vadd_scaledLattice_iff`,
  `tau1`, `tau5`, `place1`, `place5`, `crossWeight_mixedEmbedding_coord`, **`psiC_coord`**,
  `mixedEmbedding_coord_mem_vadd_iff`, **`summatory_psi_pow`**, `crossDictionary_psi`, `crossDictionary_psi_sq`,
  `hasCancellation_psiZero_unconditional`, `hasCancellation_psiZero_sq_unconditional`,
  `crossHeckeInput_unconditional`, **`hasPoleOfOrder_LH2Mixed_unconditional`**.
- **Statement.**
  - For any number field whose ring of integers is a principal ideal ring and any weight with `F(α) = w((α))`,
    `#μ_K · Σ_{N𝔞 ≤ x} w(𝔞) = Σ_{v ∈ x^{1/n}·normLeOne ∩ 𝒪} F(v)` (Mathlib's fundamental cone); `#μ = 12` for `ℚ(ζ₁₂)`.
  - `Ψ(α) = χ(α mod 12)·τ₁(α)²·τ₅(α)·τ̄₅(α)` with `τ₁ : ζ ↦ e^{2πi/12}`, `τ₅ : ζ ↦ e^{10πi/12}` matched to two
    complex places; the cosets of `12𝒪` (Mathlib's `idealLattice` of `(12)`) are the residues mod 12.
  - Hecke's dictionary for every power: `Σ_{N𝔞 ≤ x} Ψ^e(𝔞) = Σ_{β mod 12} (χ(β)^e/12) Σ_{v ∈ x^{1/4} normLeOne ∩ (ξ_β +
    12𝒪)} z₁^{2e}|z₂|^{2e}`. With 1.163's weighted count: `Σ_{N𝔞 ≤ x} Ψ₀(𝔞)`, `Σ Ψ₀²(𝔞) = O(x^{3/4})`, so the cross
    term continues to `s = 2` without a zero there, and `L(H²(E_i × E_ρ), s) = ζ(s − 1)²·L(H¹(E_i) ⊗ H¹(E_ρ), s)` has
    a double pole at `s = 2`: Tate's conjecture for `E_i × E_ρ` in its `L`-function form (rank of `NS` is 2, the
    curves not being isogenous, 1.157).
- **Absence check (8 Dec 2026).** Mathlib `FundamentalCone.lean`: counts only (`card_isPrincipal_norm_eq_mul_torsion`,
  `card_isPrincipal_dvd_norm_le`); TauCeti `DedekindZeta/UnitQuotient.lean`: tsums, not partial sums; octo (weighted
  ideal-sum transfer): the counts only; `git grep` on morley-smith-formal origin/main (`integerSetEquiv`,
  `idealSummatory`): nothing.
- **Classical link.** Hecke (1918, 1920), Größencharaktere; Deuring (1953), `L`-functions of CM elliptic curves; Tate,
  *Algebraic cycles and poles of zeta functions* (1965). The pole statement is classical. Our links: the weighted
  transfer from ideals to the fundamental cone, for any PID ring of integers; the lattice-point route (1.163) to
  Hecke cancellation in place of Hecke's functional equation. No novelty is claimed.
- **Open.** None in this chain. With 1.145 (`E_ρ × E_ρ`) and S62 (`E_i × E_i`), all three products of the two CM
  curves now have Tate in `L`-function form for `H²`; `summatory_psi_pow` holds for every power `e`, which is what
  higher-degree pieces (`H⁴` of `E_i² × E_ρ²`) need.
- **Could parallel.** Fibre: the twelve roots of unity are the only thing between ideals and lattice points; the
  cone's harmonic weight `z₁^{2e}|z₂|^{2e}` is the infinity type, and its mean zero is the whole cancellation.

### 1.167 `SixTermFar` proved by an exact rational cover with 85 boxes: Montgomery's theorem, the Epstein minimum at `ρ`, the maximum of `y⁶|Δ|` at `ρ` and Deligne's minimum `h_st(27a3) ≤ h_st(E)` with no named input (8 Dec 2026)

- **Status.** Lean, standard axioms, no named inputs, no `decide`. `TauTrack/Szpiro/MontgomeryBoxes.lean` (docstrings of
  `MontgomeryLattice.lean` updated) and `scripts/numerics/szpiro_montgomery_boxes.py`, which builds the exact rational
  bisection and writes the Lean case tree verbatim; on 1.165. Main names: `cub_pow_four_le_exp`, `div_add_le_of_ends`,
  `sqrt_three_gt_d7`, `sqrt_three_lt_d7`, **`sixTerm_box`**, `box_near`, `box_empty`, `box_ye`, `SixTermAt`,
  `sixTermFar_part0`–`sixTermFar_part18`, **`sixTermFar`**, `sixTermInequality`, `montgomeryCompact`,
  **`montgomeryThetaMinimal`**, **`epsteinMinimalAtRho`**, **`im_pow_six_mul_norm_discriminant_le_rho`**,
  **`stableFaltingsHeight_E27Q_minimal`**.
- **Statement.**
  - One box lemma: on `[x₀, x₁] × [y₀, y₁]` each of the three exponents is bounded at one corner (the functions `1/y`,
    `x²/y + y`, `(1 − x)²/y + y` are monotone in `x` and monotone or convex in `y`), `exp W ≥ cub(W/4)⁴` with
    `cub z = 1 + z + z²/2 + z³/6`, `π` and `√3` bracketed to six and seven decimals, and the box reduces to one rational
    inequality closed by `norm_num`.
  - Exact bisection of `[0, ½] × [0.86, 1.31]`: 85 certified boxes, 9 in the near-`ρ + 1` region excluded by the
    hypothesis (handled by 1.165's topograph estimate), 3 below the arc `x² + y² = 1`; 19 part lemmas of at most eight
    leaves each; the file elaborates in seconds.
  - Hence, with 1.159 and 1.165: `Θ_ρ(t) ≤ Θ_τ(t)` for every `τ ∈ ℍ`, `t > 0` (Montgomery 1988);
    `E*(ρ, s) ≤ E*(τ, s)` for `s > 1` (Rankin–Cassels–Ennola–Diananda); `Im(τ)⁶|Δ(τ)| ≤ (3Γ(1/3)⁶/(32π⁴))⁶` for every
    `τ`; and `h_st(27a3) ≤ h_st(E)` for every elliptic curve `E/ℚ` (Deligne, Bourbaki 616, at `j = 0`).
- **Classical link.** Montgomery, *Minimal theta functions* (1988); Rankin (1953), Cassels (1959), Ennola and Diananda
  (1964); Kronecker's first limit formula and Chowla–Selberg at `ρ`; Deligne, *Preuves des conjectures de Tate et de
  Shafarevitch* (1984). Our links: the lattice inequality at `ρ` with Conway's topograph relation (1.165) in place of
  Montgomery's first step; the box cover as the only numerical step, done exactly. No novelty is claimed.
- **Open.** None in this chain. Lane E's remaining input is `ModularParametrization11` (1.156).
- **Could parallel.** Fibre: the hexagonal lattice is extremal for every Gaussian test function at once (Montgomery),
  hence for every completely monotone one (Epstein zeta, the height); Cohn–Kumar–Miller–Radchenko–Viazovska's universal
  optimality of `E₈` and Leech is the same statement in dimensions 8 and 24.

### 1.168 Unfolding the Shimura lift: the kernel at the `s^λ` level as a lattice sum, the termwise law for all of `SL₂(ℤ)`, and `Φ(z) = y ∫_strip G_z` given domination (8 Dec 2026)

- **Status.** Lean, standard axioms, no named inputs. `TauTrack/ShimuraKohnen/LiftUnfold.lean`, on 1.164 and S69's
  `CosetPairs`. Main names: `hasSum_iteratedDeriv_of_bound`, `exists_twTerm_bound`, `twKerTerm`, **`hasSum_twKerV`**,
  `twKerTerm_S`, `twKerTerm_T`, `termDensity`, `hasSum_termDensity`, `rowAct`, **`termDensity_smul`**,
  **`tsum_eq_tsum_pairs`**, `tsum_cosetOfPair_complex`, **`integral_strip_eq_fdo_tsum`**, `unfoldG`,
  **`liftDensity_eq_tsum_unfoldG`**, **`shkLift_eq_strip`**, `whatC_zero_gauss`, `termDensity_zero_n`,
  **`norm_twKerTerm_zero_n_le`**, `twTerm_zero_n_tsum`.
- **Statement.**
  - Termwise differentiation of a lattice sum of entire functions under a uniform summable bound on discs; so
    `√v·K_μ = (y/2) Σ_{(a,d)} ∂_s^λ twTerm|_{s=0}` and the lift density is `(y/2) Σ_p F_z(τ; p)`.
  - The termwise law for every `γ ∈ SL₂(ℤ)`: `F_z(γτ; p) = F_z(τ; pγ)` (induction over `S`, `T`); a summable sum over
    `ℤ² ∖ 0` is a sum over primitive `v` and multiples `nv`.
  - Unfolding with complex values: `F_z(τ) = y Σ_{q ∈ PSL₂(ℤ)/Γ_∞} G_z(q⁻¹τ)` with `G_z = Σ_{n≥1} F_z(·; 0, n)`
    (unconditional), and `Φ(z) = y ∫_strip G_z dμ` given that `G_z` is measurable with finite `∫⁻_strip ‖G_z‖`
    (hypotheses of `shkLift_eq_strip`, true, not yet proved).
  - The `(0, n)` terms: only `h₀` and `θ_{1,0}` survive, the Gauss sum is `2iχ₋₄(n)`, the exponent is the perfect
    square `−π(yn/2 + is/(πy))²/v`, and a Cauchy estimate on `|s| = πy²/16` bounds `∂^λ` by
    `λ!(16/(πy²))^λ·2e^{−πy²n²/(8v) + πy²/(64v)} Σ_j e^{−πj²v}`.
- **Classical link.** Shintani (1975), Niwa (1975), Kohnen (1985) `[memory]`; the Rankin–Selberg unfolding (S69's
  `integral_strip_eq_fdo_tsum` at level one, here with complex values). No novelty is claimed.
- **Open.** (3′) the domination: `Σ_n e^{−cn²/v}`, `Σ_j e^{−πj²v}` by geometric series, `|h₀|` by `exists_bound_petNorm`
  and `exists_norm_hMu_le_exp`, finiteness of `∫ B(v) dv/v²`, measurability via Cauchy's formula and
  `continuousOn_tsum`; (4) the `u`-integral picking `c(4j²)`; (5) the `v`-integral, which needs `K_{m+½}` in closed
  form (the recurrence, absent from `Zeros/BesselK` and TauCeti's `PositiveAxisK`, listed 8 Dec 2026); (6) the match
  with `shimuraLift_eq` at `t = 4`, holomorphy and cuspidality. Hand observation, not in Lean: for one sign of `j`
  the factor `e^{−4π|j|w}` cancels `e^{4ijs/y}`, leaving a polynomial of degree `< λ` in `s`, so only the other sign
  contributes at `s^λ`.
- **Could parallel.** Fibre: the same unfolding turns the Petersson product with an Eisenstein series into a Dirichlet
  series (Rankin–Selberg); here it turns a theta lift into a sum over primitive vectors, the null-cone picture of 1.151.

### 1.169 Tate in `L`-function form for `H⁴(E_i² × E_ρ²)`: a pole of order exactly 11 at `s = 3` over `ℚ`, 18 over `ℚ(ζ₁₂)`; the threefolds `E_i² × E_ρ`, `E_i × E_ρ²` (8 Dec 2026)

- **Status.** Lean, standard axioms, no named inputs. `TauTrack/HodgeRho/{PairWeight, AlphaBeta, FourfoldEdge,
  FourfoldTate}.lean` and `scripts/numerics/hrho_fourfold.py`, on 1.166. Main names: `pairWeight`,
  `PairDictionary.toLatticeModel`, `alphaRaw`, `alphaZero`, `betaRaw`, `betaZero`, `alphaSqC_coord`, `betaSqC_coord`,
  `summatory_of_coord`, `hasCancellation_pow_of_latticeModel`, `pairDictionary_alpha`, `pairDictionary_beta`,
  `crossDictionary_psi_four`, `heckeAlpha`, `heckeBeta`, `heckePsiSq`, **`hasPoleOfOrder_LH4Fourfold`**,
  **`hasPoleOfOrder_LH4FourfoldK`**, `hasPoleOfOrder_LH2Threefold`, `hasPoleOfOrder_LH4Threefold`,
  `hasPoleOfOrder_LH2ThreefoldTwin`, `hasPoleOfOrder_LH2ThreefoldK`.
- **Statement.**
  - The weight `z₁^k z₂^l` at two complex places of `ℚ(ζ₁₂)` is a lattice model (mean zero, Lipschitz frontier,
    homogeneous); 1.166's dictionary extends to every residue-class weight `χ(π mod 12)·P(π)`, and to `α²`, `β²`
    (`α`, `β` the Hecke characters of `E_i`, `E_ρ` lifted to `ℚ(ζ₁₂)`) and `Ψ⁴`. So `α²`, `β²`, `Ψ²` cancel, continue
    to the edge and do not vanish there.
  - `L(H⁴(E_i² × E_ρ²), s) = ζ(s − 2)¹¹·L(χ₋₃, s − 2)³ L(χ₋₄, s − 2)³ L(χ₁₂, s − 2)·L(f₁₆, s − 1)² L(f₂₇, s − 1)²·
    L_K(α², s − 1) L_K(β², s − 1) L_K(Ψ, s − 1)⁸ L_K(Ψ², s)` (`f₁₆ = η(4z)⁶`, `f₂₇ = η(3z)²η(9z)²Θ_{A₂}(3z)`) has
    a pole of order exactly 11 at `s = 3`; over `K = ℚ(ζ₁₂)` the product `ζ_K(s − 2)¹⁸·…` (Mathlib's
    `dedekindZeta`) has order 18. Threefolds: `E_i² × E_ρ` and `E_i × E_ρ²` order 4 at `s = 2` (and at `s = 3` for
    `H⁴` by duality), 5 over `K`.
  - The script: Tate classes over `ℚ̄` 8 in `H²`, 18 in `H⁴`; over `ℚ(i)`, `ℚ(ρ)` 14; over `ℚ(√3)` 12; over `ℚ` 6 and
    11. Products of `ℚ`-rational divisors span all 11 (`1 + 1 + 3·3`); over `ℚ(√3)` they span 11 of 12, the extra
    class `D₄·D₃` (a `χ₋₄`-divisor on `E_i²` times a `χ₋₃`-divisor on `E_ρ²`, neither over `ℚ(√3)`, the product
    is) being the `χ₁₂` line.
- **Not in Lean.** That the product equals `L(H⁴)` as a Dirichlet series (`Λ⁴` of the Künneth factors): Euler factors
  checked at the 23 primes `5 ≤ p < 100`; the ranks 11 and 18 (script, no Galois model of the `H⁴` classes yet);
  Artin formalism `L_K(α²) = L(f₁₆)L(f₁₆ ⊗ χ₋₃)`, `L_K(β²) = L(f₂₇)L(f₂₇ ⊗ χ₋₄)` (Euler factors).
- **Classical link.** Hecke (1918, 1920) and Landau: continuation and edge non-vanishing for Größencharaktere;
  Tate (1965); Murasaki (1969) and Imai (1976): the Hodge ring of a product of elliptic curves is generated by
  divisors; Pohlmann (1968): Tate for CM abelian varieties with that property `[secondary sources]`. Our links: the
  lattice models on Mathlib's fundamental cone for every character needed. No novelty is claimed.
- **Open.** A Galois model of the `H⁴` classes (as `MixedRho` for `H²`); `Λ⁴` of the Künneth factors as an identity
  of Dirichlet series in Lean; Artin formalism in Lean. (The second and third done, and the first as a sign model, in 1.175.)
- **Could parallel.** Fibre: the `χ₁₂` class over `ℚ(√3)` is a product of two divisors neither of which is defined
  there; the same "product of two twisted halves" is the cross term of 1.157 one degree up (the split, `[[the-split]]`).

### 1.170 Routes past the two S78 walls with our own tools: Eichler–Shimura for one curve by congruences or by formal groups; the Fontaine–Laffaille comparison for `E[p]` through the formal group (8 Dec 2026)

- **Status.** Noted (the owner asked whether the walls of lanes A and D can be passed our own way). Wall D at 11 passed
  by the congruence route in 1.177, at 37 by the formal-group route in 1.184.
- **Wall D, `a_p(E) = a_p(f)` for all good `p`, for a given curve.** Mathlib and TauCeti have no Jacobian of `X₀(N)`
  (listed in 1.161). Two routes that avoid it, both starting from an explicit integral parametrization: `X(q), Y(q) ∈
  ℤ((q))` satisfying the curve's equation with `dX/(2Y + a₁X + a₃) = f(q) dq/q` (lane E round 5 builds this at 11 on
  `X₀(11)`, genus 1; at 37 the genus-one quotient `X₀(37)/w₃₇` plays the same part).
  - *Congruence route.* (i) `a_p(f) ≡ b_p(E) (mod p)` by the Cartier operator: it commutes with the integral change of
    variable `t = −X/Y = q + …`, so the coefficient of `q^{p−1}` in the pulled-back differential is `b_p` mod `p`
    (TauCeti has the Cartier operator, `RingTheory/MvPolynomial/Cartier.lean`). (ii) `b_p(E) ≡ a_p(E) (mod p)`, the Hasse
    invariant (TauCeti: ordinary ⇔ `p ∤ a_p`, `MinimalModel/OrdinaryReduction.lean`; the character-sum count
    `CharacterSum.lean`; `isUnit_mk_coeff_invariantDifferential_formalGroup_iff`). (iii) `|a_p(E)| ≤ 2√p` (TauCeti
    `HasseBound`) and Hecke's bound `|a_p(f)| ≤ 2πe·sup(y|f|)·p`. At 11, `sup y|f₁₁| ≈ 0.105` (grid estimate, not
    certified), so `|a_p(f)| ≤ 1.81p` and the difference lies in `{−p, 0, p}` for `p > 111`. (iv) At 11 the
    Eisenstein congruence mod 5 (corpus `ElevenFive/Congruence`; `E(ℚ)` has a point of order 5) gives difference
    `≡ 0 (mod 5)`, which excludes `±p`. (v) `p ≤ 111` by kernel computation. At 37 step (iv) has no analogue (trivial
    torsion); a smaller Hecke constant, or a mean-square bound from the corpus's Rankin–Selberg (`RankinSelberg/`,
    `SymSquare11`), would replace it.
  - *Formal-group route (Honda).* `t(q)` is a strict isomorphism over `ℤ_p` between `Ê` and the formal group with
    logarithm `Σ a_n(f)qⁿ/n`. The latter has Honda type `p − a_p(f)T + T²` (from the Hecke relation, by Hazewinkel's
    functional-equation lemma); `Ê` has type `p − a_p(E)T + T²` (Honda 1968–70, Atkin–Swinnerton-Dyer congruences).
    Over `ℤ_p` the type ring is commutative, and a unit multiple of one quadratic vanishes at the other's small root,
    which forces `a_p(E) = a_p(f)` (ordinary: the roots `u, p/u`; supersingular: both roots small). Exact, no bounds.
    The second type statement is the substantial part (TauCeti has formal-group heights, `FormalGroup/Height/`).
- **Wall A, the comparison `Φ` for real lattices.** For `E/ℚ_p` with good ordinary reduction, `E[p]` is an extension of
  the unramified étale quotient by `Ê[p]` (height 1, `μ_p` twisted by the unit root); the class should be the Kummer
  class of the Serre–Tate parameter, which is the shape of lane A's `j = 1` extension (the Kummer class of `1 + pk`,
  1.155). Supersingular: `Ê[p] = E[p]`, height 2, Serre's level-2 fundamental characters (lane A's open case `a = b`).
  TauCeti has `FormalGroup/`, `TateCurve/`, `TateModule/`. In general FL theory, lane A's dévissage in length two
  should induct to every length (exactness and `#T*(M) = p^{length}`). The S74 application at weight 12 (`Δ` mod 691)
  still needs the Galois representation of a modular form, which no library has.
- **Classical link.** Eichler (1954), Shimura (1958); Cartier (1957), Manin (1961) for the Hasse–Witt matrix; Hecke's
  coefficient bound; Honda (1968, 1970), Hazewinkel (1978), Atkin–Swinnerton-Dyer (1971); Serre–Tate; Fontaine–Laffaille
  (1982) `[memory]`. The combination in the congruence route (Cartier, Eisenstein mod 5, Hasse, Hecke) is ours as a
  route; each step is classical.
- **Could parallel.** Fibre: in both walls the formal group at `p` is the local object; the integral parametrization
  `t(q)` is the bridge between the `q`-expansion world of the corpus and the geometry the libraries lack.

### 1.171 Kraichnan's absolute equilibria as finite measures: the helical basis diagonalises `αE + βH`, finiteness iff `α > |β||k|`, the partition function on `S_N` with shell exponents `r₃(n)` (class numbers for `N < 32`), Kraichnan's spectra, and microcanonical measures by disintegration (8 Dec 2026)

- **Status.** Proved in Lean, with standard axioms (`S73/HelicalBasis.lean`,
  `S73/KraichnanEquilibrium.lean`, commit `73e48dc`; S73-PLAN §19).
- **Statements.** On a symmetric `S ∌ 0` with any Haar measure `μ` of `V(S)`:
  - The helical modes `h± = κa ± i(k × a)` diagonalise `αE + βH` with coefficients
    `2N_k(α ± β|k|)` (`quad_toSt`).
  - `e^{−αE−βH} dμ` is finite iff `|β||k| < α` on `S` (`isFiniteMeasure_iff`).
  - `Z(α, β)² ∏_{k ∈ S}(α² − β²|k|²) = Z(1, 0)²` (`Z_sq_mul_prod`).
  - Per mode, `⟨|û_k|²⟩ = α/(α² − β²|k|²)` and `⟨H_k⟩ = −β|k|²/(α² − β²|k|²)`
    (`integral_modeE`, `integral_modeH`).
  - On `S_N`, `Z(α, β)² ∏_{n ≤ N}(α² − β²n)^{r₃(n)} = Z(1, 0)²` (`Z_ball`), with exponents
    `12(H(4n) − 2H(n))` for `N < 32` (`Z_ball_hurwitz`). The shell `|k|² = n` has mean energy
    `r₃(n)α/(α² − β²n)` (`integral_shell_modeE`).
  - The conditional measures on `{E = e}` and on `{E = e, H = h}` are, for almost every level,
    carried by the level set, invariant under the inviscid flow, and independent of `(α, β)`
    (`microE_ae`, `microEH_ae`, `microE_eq_ae`, `microEH_eq_ae`). These rest on three general
    disintegration lemmas: `levelMeasure_ne_ae`, `map_levelMeasure_ae` and
    `levelMeasure_withDensity_ae`.
- **Classical link.**
  - Lee (1952), Kraichnan (1973, *Helical turbulence and absolute equilibrium*): realisability
    and the spectra.
  - Moses (1971), Lesieur (1972), Constantin–Majda (1988), Waleffe (1992): the helical basis.
  - Gauss (1801): `r₃` and class numbers.
  - Rokhlin (1949): disintegration.
  - Gibbs (1902), Khinchin (1949): canonical to microcanonical.

  The links of ours that reached these results are `LatticeShells` (`hasSum_r3`,
  `r3_eq_hurwitz`) and `LatticeGalerkin.ball`. Through them the partition function of the
  Galerkin truncation on `S_N` becomes a product over shells. Its exponents are the
  coefficients of `θ³`, which are Gauss's class-number counts. The equilibrium statements
  themselves are classical; the shell form of `Z` is the meeting point with the corpus.
- **Could parallel.**
  - *Gauss for every `n`.* Zagier's form is `θ³ = 12(𝓗|U₄ − 2𝓗)`, with
    `𝓗 = −1/12 + ∑ H(n)qⁿ` of weight `3/2`. Corpus pieces that could carry it:
    - `S73/PallCount` (Pall's neighbour count) gives the Hurwitz-type recursion for `r₃(p²n)`;
    - `Hub/HurwitzGeneral` gives `H(n₀f²) = h_K((μχ) ⋆ σ₁)(f)` on each square class;
    - `ShimuraKohnen/CohenEisenstein` has Cohen's relation, whose `k = 2` case is the
      square-class law of `H`;
    - `Braiding/HarmonicTheta` has the weighted theta series of `ℤ³`.

    A route: both sides satisfy the same `T(p²)` recursion on square classes and agree on
    fundamental discriminants. The second is Gauss's theorem itself for squarefree `n`; it is
    not attempted here.
  - *Free energy as lattice-point moments.*
    `2 log(Z(α, β)/Z(α, 0)) = ∑_j (β²/α²)ʲ/j · ∑_{k ∈ S_N}|k|^{2j}`. Its coefficients are the
    Epstein sums of `ℤ³` at `s = −j`, truncated (`S73/LatticeEpstein`). The helicity cumulants
    of the `β = 0` Gibbs field are therefore the Sobolev moments of S73(a) for the flat
    spectrum `|û_k|² = 1/α`, which is the white noise of `LatticeEpstein.heatMoment`.
  - *Shell spectrum as a derivative series.* The shell spectrum is
    `∑_j (β^{2j}/α^{2j+1}) Dʲ(θ³ − 1)` with `D = q d/dq`, the direction of the Serre and
    Ramanujan derivatives (quasimodular corrections at weights `3/2 + 2j`).
  - Fibre: the multiplicity `r₃(n)` of the shell `|k|² = n` is the only arithmetic input.
    Everything Gaussian factorises over shells.

### 1.172 The Shimura lift unfolded with no hypotheses, and the `v`-integral in closed form by reverse Bessel polynomials: one sign of `j` drops out (8 Dec 2026)

- **Status.** Lean, standard axioms, no named inputs. `TauTrack/ShimuraKohnen/LiftDominate.lean` (on 1.168) and
  `TauTrack/ShimuraKohnen/HalfBessel.lean`; numerical witness `scripts/numerics/shk_vintegral.py` (mpmath, 30 digits,
  largest relative error `5.8·10⁻¹⁰`, floats not asserted). Main names: `exists_norm_hMu0_le`, `absorb_le`,
  `exists_norm_unfoldG_le`, `lintegral_strip_unfoldG_ne_top`, `twKerTerm_eq_circleIntegral`, `measurable_unfoldG`,
  **`shkLift_eq_strip'`**; `jInt`, **`jInt_rec`**, `jInt_half`, `jInt_neg_half`, `psiInt`, **`psiInt_neg`**,
  `psiInt_rec`, `besselTheta`, **`psiInt_closed`**, `lOp_iterate_besselTheta`, **`iteratedDeriv_psiInt_pos`**,
  **`iteratedDeriv_psiInt_neg`**.
- **Statement.**
  - The domination of 1.168 proved: `‖h₀(τ)‖ ≤ A(v + v⁻¹)^{λ+1}e^{−πv/2}`, the `e^{−c/v}` factor absorbs the powers,
    `‖G_z‖ ≤ K v² e^{−πv/4}` by a geometric series in `q = e^{−πy²/(8v)}`; `G_z` is measurable (a pointwise limit of
    partial sums, each term continuous through Cauchy's integral for the `s^λ` coefficient) and `∫⁻_strip ‖G_z‖ < ∞`.
    So `Φ(z) = y ∫_strip G_z` holds with no hypothesis beyond the weight (`shkLift_eq_strip'`).
  - `J_ν(a, b) = ∫₀^∞ v^{ν−1}e^{−av−b/v} dv` satisfies `aJ_{ν+1} = νJ_ν + bJ_{ν−1}` (integration by parts) and
    `J_{±½}` are `√(π/a)e^{−2√(ab)}`, `√(π/b)e^{−2√(ab)}` (Mellin); for `Ψ_ν(c, w) = ∫ v^{ν−1}e^{−π(w−2cv)²/v} dv`:
    `Ψ(−c) = e^{−8πcw}Ψ(c)` and the closed form `Ψ_{m+½}(c, w) = θ_m(4πcw)/(2c(8πc²)^m)` with the reverse Bessel
    polynomials `θ_{m+2} = (2m + 3)θ_{m+1} + X²θ_m`.
  - `(d/dX − 2)^{m+1}θ_m = (−2)^{m+1}X^m`, hence for `c > 0`: `∂_w^{m+1}Ψ_{m+½}(c, w) = 0`, and
    `∂_w^{m+1}Ψ_{m+½}(−c, w) = 2π(−2)^{m+1}(2πw)^m e^{−8πcw}`: only `j < 0` survives at `s^λ`, and the derivative is
    taken last, on a closed form. This proves the hand observation recorded in 1.168.
- **Classical link.** Watson, *Treatise* §3.71 `[memory]`: `K_{n+½}` in closed form and `K_{ν+1} = K_{ν−1} + (2ν/x)K_ν`,
  here as `aJ_{ν+1} = νJ_ν + bJ_{ν−1}` with no Bessel function defined; Krall and Frink (1949), Grosswald, *Bessel
  Polynomials* (1978) `[memory]`: the reverse Bessel polynomials; Shintani (1975), Niwa (1975) `[memory]`: the vanishing of
  one sign of `j` is the archimedean step that leaves only the `χ₋₄`-twisted Dirichlet series. Our link: the
  `v`-integral reached the Bessel closed forms through real-variable recurrences and the operator `d/dX − 2`. No
  novelty is claimed.
- **Open.** (5′) differentiation under the `v`-integral, `λ` times, with the `e^{−c/v}` absorption of `absorb_le`, and
  the chain rule from the `s`-coefficient to `∂_w`; (4) the `u`-integral, picking `c(4j²)` by orthogonality after
  swapping with the bounds above; (5) the exchange of `Σ_{n,j}` with `∫ dv/v²`; (6) the match
  `Φ(z) = C_λ Σ_{n, J ≥ 1} χ₋₄(n)n^{λ−1}c(4J²)e(Jnz)`, `C_λ = −4i(2i)^λ` (by hand, not checked), with
  `shimuraLift_eq` at `t = 4`, then holomorphy and cuspidality.
- **Could parallel.** Fibre: the same closed forms `K_{m+½}` give the Fourier coefficients of the non-holomorphic
  Eisenstein series `E(z, s)` at `s = m + 1` (`Zeros/BesselK`, `Zeros/EisensteinFourier`), so the `θ_m` recurrence
  could serve both.

### 1.173 The modular parametrization of 11a1 with Manin constant 1: the period lattice of 11a1 is `2πi·Λ_f` (8 Dec 2026)

- **Status.** Lean, standard axioms, no named inputs: `ModularParametrization11` (1.156) is now a theorem.
  `TauTrack/Szpiro/{X0ElevenCurve, CurveLift, X0ElevenParametrization}.lean`; docstring of `ModularDegree11.lean`
  updated. Witness `scripts/numerics/szpiro_x0_11_parametrization.py` (exact `q`-series identities to `q^{119}` and
  `q^{103}`; PARI's `ellztopoint` at `ω₁/5`, asserted as inequalities). Main names: `curve_identity`, `D_P`,
  `tendsto_X_fricke`, `CurveLift.exists_lift`, `eich_smul`, `lift_eich`, `Lf_le`, `hdiff_eq_zero`, `g₂_g₃_Lf`,
  **`modularParametrization11`**, `periodLattice_E11C_eq_Lf`, **`cusp_zero_order_five`**,
  **`covolume_periodLattice_E11C_eq`**, `zagier_degree_E11C_eq_one`, **`tendsto_LSeries_symSq11_area_E11C`**; in `FaltingsHeight.lean`, **`faltingsHeight_E11Q_eq`**
  (`h(11a1) = −(1/2) log(4π²⟨f, f⟩)`), `zagier_degree_faltingsHeight_E11Q_eq_one`,
  `tendsto_LSeries_symSq11_faltingsHeight_E11Q`.
- **Statement.**
  - Fricke's functions `X = F₄/g²`, `2Y + 1 = G₈/g⁴` on `Γ₀(11)`, `g = η(z)²η(11z)²`, satisfy the equation of 11a1
    and `DX = g(2Y + 1)` (Sturm bounds); `X(W₁₁τ) → 16` at the cusp `0`.
  - Elliptic logarithm: on a preconnected open set a holomorphic curve `(p, q)` on `Q² = 4P³ − g₂P − g₃` with
    `dp = e′q` lifts as `(℘, ℘′)(e + c)` (inverse function theorem; `CurveLift.exists_lift`). Applied to Fricke's
    point and the Eichler integral `𝓔(τ) = 2πi∫_{i∞}^τ f`: `(P, Q) = (℘_Λ, ℘′_Λ)(𝓔 + c)` for any lattice with the
    invariants `124/3`, `2501/27` of 11a1, and `Γ₀(11)`-invariance gives `2πiΛ_f ⊆ Λ`.
  - Index one: `℘_{2πiΛ_f}∘𝓔 − ℘_Λ∘𝓔` is a modular function of weight 0 for `Γ₀(11)`, holomorphic on `ℍ`, bounded at
    both cusps, hence constant (Mathlib's `ModularForm.eq_const_of_weight_zero`), hence 0; so `2πiΛ_f` has the same
    `g₂`, `g₃` and TauCeti's `lattice_eq_iff_g₂_eq_and_g₃_eq` closes it. No interval bounds are used.
  - Corollaries now unconditional: `Area(ℂ/Λ_{11a1}) = 4π²⟨f, f⟩`, Zagier's degree `1`, `L(Sym² f, s) → 2π·Area/11`.
  - The cusp `0`: `κ₀ = 2πi∫₀^{i∞} f` is not a period, `5κ₀` is, `℘(κ₀) = 47/3`, so `x = 16` (the `y`-value, `60` or
    `−61`, is not in Lean).
- **Classical link.** Fricke–Klein's parametrization `X₀(11) ≅ 11a1` (Fricke 1922 `[memory]`); the Abel–Jacobi map as
  the elliptic logarithm (Silverman, VI.3 `[memory]`); Manin's constant `1` for 11a1 (Manin 1972, Edixhoven 1991,
  Cremona's tables `[memory]`); Zagier (1985) at `deg φ = 1`; Ogg (1973): the cuspidal class `(0) − (∞)` has order 5.
  Our link: equality of the invariants `g₂`, `g₃` through a weight-0 modular function, with Fricke's functions built
  from `E₄`, `E₂*` and the corpus's `η²(z)η²(11z)`; no covolume numerics. No novelty is claimed.
- **Survey, 8 Dec 2026.** morley-smith-formal origin/main (git grep: modular parametri, manin constant, elliptic log,
  `X₀(11)`, periodLattice): only BirchSwinnertonDyer/{Curve11, Curve11ThreeInputs, ManinLattice11, GeodesicFive} and
  BirchSwinnertonDyerCM/Period27Lattice, which state Manin's constant as an input; the workshop has the same inputs
  (S51/ManinInput, S52/BSD11Three); octo (scope all, four queries) best distance 0.81, unrelated; TauCeti at
  `0ebf08ec8a` and Mathlib: no hits for modular parametri, ellipticLog, elliptic log, Manin constant.
- **Open.** The bridge "for `Δ < 0` the real period is the least positive real point of `periodLattice`" between
  TauCeti's `minimalRealPeriod` (an integral over the real locus) and `periodLattice`; with it this theorem discharges
  S52's `maninLattice`, leaving BSD for 11a1 with modularity and `Ш` as inputs. The `y`-value at the cusp `0`.
  (The bridge and modularity done in 1.177.)
- **Could parallel.** Fibre: the same route (Fricke functions, elliptic logarithm, a weight-0 function that must be
  constant) should give the parametrization at the other genus-one levels whose newform is an eta quotient,
  `N = 14, 15, 20, 24, 27, 32, 36` (Martin 1996 `[memory]`); at 27 it would meet 27a3, the curve of Deligne's
  minimum (1.159, 1.167).

### 1.174 Fontaine–Laffaille dévissage in every length for modules with a rank-one flag; the comparison `E_q[p] ≅ T*(M)` for Tate curves with `p | v(q)` (8 Dec 2026)

- **Status.** Lean, standard axioms, no named inputs. `TauTrack/FontaineLaffaille/FlagDevissage.lean` (on
  `RankTwoDevissage`) and `TauTrack/FontaineLaffaille/TateComparison.lean` (on `RankTwoKummerClass`, `RankTwoDevissage`,
  `RankTwoBridge`). Main names: `IsStrictExact.homEquivQ`, `IsStrictExact.nat_card_hom_cris_quot`,
  `IsStrictExact.comp_eq_zero_iff_gen`, `IsStrictExact.nat_card_eq_mul`, `HasRankOneFlag`,
  **`HasRankOneFlag.nat_card_hom_cris_eq`**, `IsStrictExact.flag_length_add`, **`IsStrictExact.exists_comp_eq_of_flag`**;
  `TateQuot`, `tateTors`, `tateGal`, **`exists_tate_comparison_of_eq`**, `exists_kummer_comparison`,
  `exists_eq_one_add_mul_mul_pow`, **`exists_tate_comparison`**, **`not_resSplit_of_tateComparison`**.
- **Statement.**
  - For a strict sequence `0 → A → E → M_b(u′) → 0` (`b ≤ p − 2`, `u′ ≠ 0`) the morphisms `E ⟶ X` are the pairs
    `(g : A ⟶ X, y ∈ Fil^b X)` with `φ_b y = g(c) + u′y`, so `#T*(E) = #T*(A)·p` and restriction to `A` is onto; for any
    strict sequence, `T*` is exact in the middle and `#E = #A·#B`. For modules with a flag of rank-one quotients
    (`HasRankOneFlag E n`, an inductive predicate): `#T*(E) = #E = p^n`, lengths add, and `0 → T*(B) → T*(E) → T*(A) → 0`
    is exact. Length here is length as a `W`-module: a simple FL object of rank two (Serre's `ω₂`, the supersingular
    case) has no rank-one flag and is not covered.
  - Over `K̄ = PadicAlgCl p`, `p` odd, with `TateQuot q = K̄ˣ/q^ℤ` and `tateTors q` its `p`-torsion: if
    `q = (1 + pk)γ^p`, `γ ∈ ℚ_pˣ`, `q` not a root of unity, there is an additive bijection
    `Φ : T*(M(1, 1, 1, −k)) ≃ tateTors q` commuting with `G_{ℚ_p}`, `Φ(i(π ≫ g_ζ) + j f_β) = ζ^i(βγ)^j`. Every
    `q ∈ ℤ_p ∖ 0` with `p | v(q)` has this form, so for every Tate parameter with `‖q‖ < 1`, `p | v(q)`, the class of
    the FL module is `c = −k`, the Kummer class of `q`. With S74's bridge: a residually upper-triangular `σ` whose
    reduction is such a `tateTors q` with `p ∤ k` is not `ResSplit`.
  - `tateTors q` is the `p`-torsion of the Tate quotient; that it is `E_q(K̄)[p]` is Tate's uniformization (classical,
    not formalised: TauCeti's `tateDivisionPoint` needs a complete field, and `PadicAlgCl` is not complete).
- **Classical link.** Fontaine–Laffaille (1982) `[memory]`: the length formula and exactness of `T*`, here for flagged
  modules; Serre (1987, §2.4) `[memory]`: for a Tate curve, `E_q[p]` is peu ramifié iff `p | v(q)`, with class the Kummer
  class of `q`; Kummer theory of `K̄ˣ/q^ℤ`. Our link: the comparison is the explicit bijection
  `ζ^i(βγ)^j ↔ i(π ≫ g_ζ) + j f_β` on the truncated crystalline period of 1.148, and the lane's `j = 1` extension
  (1.155) is the Tate curve's `p`-torsion. No novelty is claimed.
- **Open.** The comparison `Φ` of 1.150 is no longer an input for Tate curves with `p | v(q)`; it stays for good
  ordinary reduction (the Serre–Tate parameter in `1 + 𝔪_{W(𝔽̄_p)}` with a Frobenius twist; none of the libraries has
  Serre–Tate) and for the crystalline lattice of `ρ_f` in weight `k ≤ p − 1`. Not started: the irreducible rank-two
  object `ω₂` (`z^{p²} = −uϖz`; the lower bound `p²` is elementary, the upper bound needs a degree-`p²` analogue of
  `exists_root_integer`). Also open: extensions of flagged modules are flagged (needs sub-objects of FL modules); full
  faithfulness on the image; `E_q[p] = tateTors q` through a complete finite extension `ℚ_p(ζ, β)`; the split direction
  `p | k`.
- **Could parallel.** Fibre: the Kummer class of `q` modulo `p`-th powers is the local shadow of the global Kummer
  classes of `GaloisSelmer/KummerPlane` over `ℚ(μ_ℓ)`; a Tate curve over `ℚ` (multiplicative reduction at `p`) would
  join the two.

### 1.175 `H⁴(E_i² × E_ρ²) = Λ⁴H¹` as Euler factors and as a Dirichlet series; Artin formalism for `α²`, `β²` at every prime; a Galois model of the `H⁴` Tate classes, ranks 11 and 18 equal to the pole orders (8 Dec 2026)

- **Status.** Lean, standard axioms, no named inputs. `TauTrack/HodgeRho/{AlphaBetaLocal, FourfoldEuler,
  FourfoldClasses}.lean`, on 1.169. Main names: `lambdaFour_eq_kunnethH4`, `kunnethH4_eq_h4Factors`,
  `lambdaFour_eq_h4PS`, `bell_h4AF_mul_lambdaFour`, `hasSum_h4AF`, **`LH4Fourfold_eulerFactor`**,
  `localIdentityPsiSq`, `heckeAlpha_L_eq`, `heckeBeta_L_eq`, `localIdentityAlpha_all`, `localIdentityBeta_all`,
  **`normCoeff_alphaRaw_eq`**, `normCoeff_betaRaw_eq`, `finrank_inv4`, `map₂_wedge_galQ`, `sqrt3_classes`,
  **`tate_fourfold_table`**. 220 theorems, `#print axioms` rechecked by the main session.
- **Statement.**
  - In any commutative ring, if `uu′ = vv′ = P`, the product of `1 − (∏_{j∈S} λ_j)X` over the 70 four-element subsets
    `S` of `u, u′, u, u′, v, v′, v, v′` is `(1 − P²X)¹⁸` times the factors of `{u², u′²} ⊗ {v², v′²}`,
    `{u², u′²}`⁴, `{v², v′²}`⁴ and `(H¹(E_i) ⊗ H¹(E_ρ))`⁸ (`lambdaFour_eq_kunnethH4`); the 70 subsets fall into 19
    types, counted by `decide +kernel` one type at a time. This is 1.169's product in each of the four splitting types
    of `p` in `ℚ(ζ₁₂)`.
  - For `p ≥ 5`, with `u, u′` and `v, v′` the Frobenius roots of `E_i` and `E_ρ`, the Bell series at `p` of `h4AF`
    (the Dirichlet convolution of the ten coefficient sequences of 1.169) is `det(1 − X·Frob_p | Λ⁴H¹)⁻¹`, and
    `LH4Fourfold s = Σ h4AF(n) n⁻ˢ` absolutely on `Re s > 3`. So 1.169's product is the Euler product of `Λ⁴H¹` at
    every `p ≥ 5`.
  - Artin formalism as identities of arithmetic functions, every prime included: the ideal sums of `α²` over `ℚ(ζ₁₂)`
    are `f₁₆ ⋆ (f₁₆ ⊗ χ₋₃)` and those of `β²` are `f₂₇ ⋆ (f₂₇ ⊗ χ₋₄)`; hence `L_K(α², s) = L(f₁₆, s)L(f₁₆ ⊗ χ₋₃, s)`
    and `L_K(β², s) = L(f₂₇, s)L(f₂₇ ⊗ χ₋₄, s)` on `Re s > 2`. At inert primes the local identity is Graeffe's
    root-squaring `P(X)P(−X) = Q(X²)` (the operator `V₂`). `L_K(Ψ²)` has the Rankin–Selberg factor of `f₁₆ ⊗ f₂₇` at
    every `p ≥ 5`.
  - The Galois model: `(ℤ/12)ˣ ≅ V₄` acts on the Tate monomials of `Λ⁴` by signed permutations. Invariants in `H⁴`:
    18, 14, 14, 12, 11 over `ℚ(ζ₁₂)`, `ℚ(i)`, `ℚ(ρ)`, `ℚ(√3)`, `ℚ`; in `H²`: 8, 7, 7, 6, 6. Products of divisors
    defined over the same field span all classes over `ℚ(ζ₁₂)`, `ℚ(i)`, `ℚ(ρ)` and `ℚ`; over `ℚ(√3)` the twelfth class
    is `D₄·D₃`, neither factor defined there. `tate_fourfold_table`: rank = pole order of `L(H⁴, s)` at `s = 3`,
    11 over `ℚ` and 18 over `ℚ(ζ₁₂)` (and 4, 5 for the threefolds' `H²`).
- **Not in Lean.** `Λ⁴` against the factors at `p = 2, 3` (bad reduction; `α²`, `β²` alone are proved there); `Ψ²`
  at 2 and 3, and a separate Rankin–Selberg object `L(f₁₆ ⊗ f₂₇)`; continuation of `L(f₁₆ ⊗ χ₋₃)` and
  `L(f₂₇ ⊗ χ₋₄)` one at a time (their products continue through `heckeAlpha.L`, `heckeBeta.L`). The class model is a
  sign model of the `ℓ`-adic action on the CM eigenlines, not yet tied to the Tate modules of 1.145/1.152 or to
  `D₄`, `D₃` as cycles. `scripts/numerics/hrho_fourfold.py` is now a cross-check only.
- **Classical link.** Weil: `H*(A) = Λ*H¹(A)` for an abelian variety; Künneth; Artin (1923–30) and Mackey: `L` of an
  induced representation; Rankin (1939) and Selberg (1940); Dandelin (1826) and Graeffe (1837): root-squaring;
  Hecke and Deuring: `L`-functions of CM curves; Murasaki (1969) and Imai (1976): divisors generate the Hodge ring of
  a product of elliptic curves; Tate (1965) `[secondary sources]`. Our links: the 19 subset types checked by kernel
  decision; Artin formalism as `normCoeff` identities of arithmetic functions over Mathlib's ideals; the Bell series
  of a ten-fold convolution as the Euler factor. No novelty is claimed.
- **Open.** The genuine Galois action on `Λ⁴V_ℓ` and the classes `D₄`, `D₃` as divisors (graphs, as in
  the four curves of S43); `p = 2, 3`; the Rankin–Selberg object.
- **Could parallel.** Fibre: a Tate class is a neutral state. With `uū = vv̄ = p` the monomials of weight `p²` are
  the four-element subsets with as many `u` as `ū` and as many `v` as `v̄`: `1 + 1 + 2⁴ = 18`, the charge-zero sector
  at half filling of eight fermion modes carrying two `U(1)` charges (the vacuum sector of the Fock space in
  `docs/S53-PLAN.md`); Galois descent is a sign representation of `V₄` on that sector, and `D₄·D₃` is a neutral state
  made of two charged halves (the split of 1.157).

### 1.176 The Shimura lift at `D = −4` as a cusp form: `Φ = C_λ Σ_N (Σ_{de = N} χ₋₄(d)d^{λ−1}c(4e²)) qᴺ` of weight `2λ` for `SL(2, ℤ)`, Hecke's Euler product for a Kohnen eigenform (8 Dec 2026)

- **Status.** Lean, standard axioms, no named inputs. `TauTrack/ShimuraKohnen/{VIntegral, LiftFourier,
  LiftCusp}.lean`, on 1.172; numerical check of the constant `scripts/numerics/shk_constant.py` (mpmath, relative
  errors at most `2.4·10⁻²¹` for `λ = 1, 2, 3, 5`, floats not asserted). Main names: `iteratedDeriv_integral`,
  `psiC`, `iteratedDeriv_psiC_neg`, `dKer_eq`, **`vKer_neg_half`**, `hasSum_tT`, `tsum_lintegral_tT_ne_top`,
  `hMu0_eq_qser`, `integral_Ico_qser_mul`, **`integral_strip_tT`**, `hasSum_integral_strip_tT`,
  `integral_strip_tT_of_nonneg`, **`hasSum_shkLift`**, **`twistAF_four`**, `liftCoeff`, `shimuraLift_four_apply`,
  **`hasSum_shkLift_pnat`**, **`shkLift_eq_qser`**, **`shkCusp`**, `shkCusp_apply`, **`liftCoeff_eq_hecke`**,
  `hasSum_shkLift_hecke`. 90 theorems, `#print axioms` rechecked by the main session.
- **Statement.** For `h = Σ c(N)qᴺ` a plus-space cusp form of weight `λ + ½`, `λ` odd, and `Φ` its theta lift
  against the `χ₋₄`-twisted kernel of 1.162:
  - (5′) differentiation `λ` times under the `v`-integral, by Cauchy estimates for a holomorphic family `Ψ(w)` on a
    ball (the `e^{−c/v}` absorption of 1.172 gives the domination) and the identity theorem for the closed forms;
    `V_{m+1}(y, yn/2, −J) = (−2i)^{m+1}(2/y)n^m e^{−2πJny}`, and `V = 0` for `j > 0`;
  - (4) on the strip, Fubini and orthogonality on `[0, 1)` pick out `c(4j²)` from `h₀ = Σ c(4m)qᵐ`;
  - (5) the sum over `(n, j)` and the strip integral commute (the majorant `K v² e^{−πv/4}` of 1.172, no bound on
    `c(4m)` needed); the terms `j ≥ 0` vanish, and
    `Φ(z) = C_λ Σ_{n, J ≥ 1} χ₋₄(n)n^{λ−1}c(4J²)e(Jnz)` with `C_λ = −4i(2i)^λ`;
  - (6) `twistAF (λ + 1) 4 d = χ₋₄(d)d^{λ−1}` (Kronecker's `(−4/p) = χ₋₄(p)`), so the coefficients are 1.162's
    `shimuraLift` at `t = 4`: `A(N) = C_λ Σ_{de = N} χ₋₄(d)d^{λ−1}c(4e²)`; `Φ = Σ A(N)qᴺ`, and with the `S`-law of
    1.164 `Φ` is a cusp form of weight `2λ` for `SL(2, ℤ)` (`shkCusp`). For a Kohnen eigenform with eigenvalues
    `ev(p)`, `A(N) = C_λ c(4)·λ_ev(N)`, Hecke's multiplicative coefficients of weight `2λ`.
- **Not in Lean.** `shkCusp` as a Hecke eigenform under the Hecke operators of `S_{2λ}` (only its coefficients are
  proved multiplicative); `Φ ≠ 0` when `c(4) ≠ 0` (immediate from `A(1) = C_λ c(4)`, not stated); a nonzero
  eigenform `h` with `λ` odd (`hev` is witnessed by `h = 0` only); `C_λ = (−1)^{(λ+3)/2}2^{λ+2}` for odd `λ`.
- **Classical link.** Shimura (1973); Shintani (1975), Niwa (1975): the correspondence as a theta lift; Kohnen
  (1980, 1985): the plus space and the coefficient formula `Σ_{d | N} (D/d)d^{λ−1}c(|D|N²/d²)` at `D = −4`
  `[memory]`. Our links: the `v`-integral through 1.172's reverse Bessel polynomials and a holomorphic family in `w`;
  the cusp form built from its `q`-series and the `S`-law (`Siegel.cuspFormOfQSeries`) rather than from the
  Petersson-adjoint characterisation. No novelty is claimed.
- **Open.** The witness `h = phiTenPlus` (`Siegel/PlusSpaceCusps.lean`, weight 19/2, `λ = 9`), lifting into
  `S₁₈ = ℂ·ΔE₆`; Hecke equivariance as operators; Waldspurger and Kohnen–Zagier.
- **Could parallel.** Fibre: the only surviving terms are `j < 0`, one half of the lattice, and the lift reads off
  `c(4J²)`, the coefficients on one square class. The same "half the lattice, one square class" is the
  Eichler–Zagier step `φ ↦ h` of 1.42 (`h·θ = φ(4τ, 0) + q·φ(4τ, 2τ)`), so the two steps compose to the
  Saito–Kurokawa chain `χ₁₀ ← φ₁₀,₁ → h → ΔE₆` that S66 built from the other end.

### 1.177 Eichler–Shimura for 11a1 by the congruence route: `a_p(E) = a(p)` for every `p ≠ 11`, so modularity of 11a1, the rank clause of BSD, and BSD for 11a1 given `#Ш = 1`; the real period of a curve with `Δ < 0` as the least real lattice point (8 Dec 2026)

- **Status.** Lean, standard axioms, no named inputs. `TauTrack/Szpiro/{RealPeriodLattice, ManinLattice11,
  HasseInvariant, CartierHasse, EichlerShimura11}.lean`, on 1.173 and lane D's `BSDLadder/{RankClause, Velu11}`.
  Main names: **`RealPeriod.realPeriod_eq_of_lattice`**, `realPeriod_baseChange_eq`, **`maninLattice_E11Q`**,
  `realPeriod_E11Q`, `minimalRealPeriod_E11Q_eq_five_mul_Lf_one`, `BSDInputs11Two`,
  **`Hasse.frobeniusTrace_eq_coeff`**, `Cartier.theta`, **`Cartier.frobeniusTrace_eq_coeff_pred`**, `relZ`,
  `frobeniusTrace_curve11a2_eq_newform11_zmod`, **`abs_newform11_le`**,
  **`frobeniusTrace_curve11a2_eq_newform11`**, **`modularity_E11Q`**, **`analyticOrderAt_eq_finrank_E11Q`**,
  `exists_isContinuationOn_univ_E11Q` (added by the main session: the rank clause applies to an entire continuation),
  `birchSwinnertonDyer_E11Q_of_sha`, **`birchSwinnertonDyer_E11Q_of_card_sha`**, `bsdInputs11_of_card_sha`. 88
  theorems, `#print axioms` rechecked by the main session.
- **Statement.**
  - *The real period.* For a real Weierstrass curve with `Δ < 0` and a lattice with `g₂ = c₄/12`, `g₃ = c₆/216` whose
    real points are `ℤω`, `ω > 0`, TauCeti's `realPeriod` (an integral over the real locus) is `ω`: the lattice is
    stable under conjugation, `℘` is injective on `(0, ω/2)`, and `∫ dX/√(4X³ − G₂X − G₃) = ω/2` by change of
    variables. For 11a1 (`Δ = −11⁵`, global minimal) with 1.173's parametrization this discharges S52's `maninLattice`:
    `Ω = 10πκ = 5·L(f, 1)`.
  - *Hasse.* Over `𝔽_p`, `p` odd, `a_p ≡ [x^{p−1}](4x³ + b₂x² + 2b₄x + b₆)^{(p−1)/2} (mod p)` (Euler's criterion
    and power sums over `𝔽_p`).
  - *Cartier at `q⁰`.* If `A, B, h ∈ 𝔽_p⟦q⟧` with `A(0) ≠ 0`, `h(0) = 1`,
    `B² = 4A³ + b₂A²q² + 2b₄Aq⁴ + b₆q⁶` and `θA − 2A = hB` (`θ = q d/dq`), that is `x = A/q²` is a formal point with
    `dx/(2y + a₁x + a₃) = h dq`, then `a_p(W) ≡ [q^{p−1}]h (mod p)`. Proof: `h·B^p = Σ c_k A^k q^{2l}(θA − 2A)` by
    homogenizing (Mathlib's `Polynomial.homogenize`); every term with `k ≠ p − 1` is `(θV + V)/(k + 1)`, which has no
    `q^{p−1}` coefficient, and `B^p = B(q^p)`. Only the constant term of the Cartier image is needed.
  - *At 11.* Fricke's relation over `ℤ⟦q⟧` (`12000·G² = g²(4F³ − …)`, transferred from `ℂ`) reduced mod `p ≥ 7`
    gives `a_p(E) ≡ a(p) (mod p)`. Hecke's recursion with Mathlib's `a(n) = O(n)` gives `|a(p)| ≤ p + 1` (else
    `|a(p^j)| ≥ (p + 1)^j`); Hasse's bound (TauCeti); the Eisenstein congruence mod 5 (`ElevenFive/Congruence`) makes
    the difference `5pm`, and the bounds force `m = 0`. `p = 2, 3, 5` by point counts. Hence
    `a_p(11a1) = a(p)` for all `p ≠ 11`, `L(E, s) = L(η(z)²η(11z)², s)` coefficientwise, every continuation of
    `L(E, s)` through `1` has order `0 = rank E(ℚ)` there (and one exists, entire), and BSD for 11a1 holds given
    `Ш[p] = 0` for odd `p` (`Ш[2] = 0` is lane D's) or `#Ш = 1`.
- **Classical link.** Eichler (1954), Shimura (1958): `T_p = F + V` on `X₀(N)`; Fricke and Klein: `X₀(11)` and its
  equation; Cartier (1957), Manin (1961): the Cartier operator and the Hasse–Witt matrix; Deuring: the Hasse invariant;
  Atkin and Swinnerton-Dyer, Honda: the related congruences; Hecke's bound and Hasse's bound; Mazur's Eisenstein ideal
  at 11; Manin (1972), Edixhoven (1991): Manin's constant; Silverman, *Advanced Topics* V.2, Cremona §3.7: the real
  period `[memory]`. Our links: Fricke's integral parametrization (1.173) in place of the Jacobian of `X₀(11)`; the
  Cartier operator only at `q⁰`; Hecke's `O(n)` and the recursion in place of a certified `sup y|f|`, so the finite
  check is `p ≤ 5`. This is route (i)–(v) of 1.170 with step (iii) improved. No novelty is claimed.
- **Literature, 8 Dec 2026** (`docs/LITERATURE-MODULARITY-ROUTES.md`). The Cartier step is Katz (1973), Lemmas
  3.6.1 and A3.3.3, and Honda (1968), Corollary 3; the closing combination (Hecke `O(n)`, Hasse, Mazur's congruence
  mod 5) was not found for 11a1. The FLT repository `anthropics/fermats-last-theorem` has the Cartier operator as
  `U_p` in Lean (`ModularCurve.coeff_qExpansionDiffAlong_cartier_pow`) and the Eichler–Shimura congruence in the
  form the FLT proof needs.
- **Not in Lean.** `Ш(11a1)`; the real-period bridge for `Δ > 0` (`Ω = 2ω`); the full congruences
  `a(mp) ≡ a_p a(m)` (Atkin–Swinnerton-Dyer), not needed here.
- **Open.** The same route at 37 (lane D's `Traces37`): `X₀(37)/w₃₇`, with step (iv) replaced since 37a1 has trivial
  torsion; at 27 and 32 (CM, already modular in the corpus) as calibration; `Ш[5]` for 11a1 by 5-isogeny descent.
- **Could parallel.** Fibre: one integral `q`-parametrization carries everything — the period lattice (1.173), Manin's
  constant, and now Frobenius traces, by reading the pulled-back differential at `q^{p−1}`. It is the Eichler integral
  of 1.173 read mod `p`.

### 1.178 The lift of `φ₁₀,₁` is `−4096·ΔE₆`; Hecke equivariance `T(p)∘Φ = Φ∘T(p²)` at every prime; the Saito–Kurokawa eigenvalues of `χ₁₀` derived (8 Dec 2026)

- **Status.** Lean, standard axioms, no named inputs. `TauTrack/ShimuraKohnen/{LiftWitness, LiftHecke}.lean`, on
  1.176; `scripts/numerics/shk_kohnen_zagier.py` (exact integers asserted; Kohnen–Zagier ratios printed, not
  asserted). Main names: `hev_ten`, `hTen_coeff_four`, `liftCoeff_one`, **`shkCusp_ne_zero`**,
  `qExpansion_coeff_shkCusp`, `exists_eq_smul_discriminant_mul_E₆`, **`shkCusp_hTen_apply`**, **`heckeAF_evTen`**,
  `evTen_two`, `evTen_three`, `phiTenCoeff_twelve`, `phiTenCoeff_twentySeven`, **`hecke_chiTen_two`**,
  **`hecke_chiTen_three`**, **`liftC_of_odd`**, `kohnenT_sqCoeff`, `conv_heckeStep`, `liftCoeff_plusHecke`,
  **`heckeT_shkCusp`**, `heckeT_shkCusp_of_eigen`, `heckeSlash_discriminant_mul_E₆`. 45 theorems, `#print axioms`
  rechecked by the main session.
- **Statement.**
  - `Φ ≠ 0` whenever `c(4) ≠ 0` (`A(1) = C_λ c(4)`), and `C_λ = (−1)^{(λ+3)/2}2^{λ+2}` for odd `λ`.
  - The witness `h = phiTenPlus ∈ S⁺_{19/2}` (from `φ₁₀,₁`, `λ = 9`) is a Kohnen eigenform with
    `ev(p) = c(3p²) + (−3/p)p⁸`, and `c(4) = −2`. Since `S₁₈ = ℂ·ΔE₆` (Mathlib's `discriminantEquiv`),
    `Φ(h) = −4096·ΔE₆` (`C₉ = 2048`), and the Hecke series of `ev` is `ΔE₆`: `ev(p) = τ₁₈(p)` at every prime
    (`τ₁₈(2) = −528`, `τ₁₈(3) = −4284`). Down the chain, `c(12) = −272` and `c(27) = −4284` of `φ₁₀,₁` are read off
    from `ΔE₆`, and `T(2)χ₁₀ = 240·χ₁₀`, `T(3)χ₁₀ = 21960·χ₁₀`, which is `τ₁₈(p) + p⁹ + p⁸`.
  - For every plus form, eigen or not, and every prime `p` (2 included):
    `T(p)(Φ(h)) = Φ(T(p²)h)` with TauCeti's `heckeTCuspLevelOne`, through
    `(T(p²)c)(4n²) = c(4p²n²) + [p ∤ n]χ₋₄(p)p^{λ−1}c(4n²) + [p | n]p^{2λ−1}c(4n²/p²)` and Hecke's step on the
    twisted convolution. So the lift of an eigenform is an eigenform with the same eigenvalue, and
    `T(p)(ΔE₆) = (c(3p²) + (−3/p)p⁸)·ΔE₆`.
- **Not in Lean.** Kohnen–Zagier `c(|D|)²/⟨h, h⟩ = ((λ−1)!/π^λ)|D|^{λ−½}L(f, D, λ)/⟨f, f⟩` (the script finds
  `c(|D|)²/(|D|^{17/2}L(f, D, 9))` constant to `3.8·10⁻²⁹` over ten fundamental `D` from `−3` to `−24`); `T(n)` for
  composite `n`; Kohnen's isomorphism `S⁺_{λ+½} ≅ S_{2λ}` (injectivity, surjectivity).
- **Classical link.** Shimura (1973), Kohnen (1980): Hecke equivariance of the lift; Eichler and Zagier (1985):
  `J_{k,1} ≅ S⁺_{k−½}`; Maass, Andrianov, Zagier (1979–81): the Saito–Kurokawa lift, `λ_χ₁₀(p) = a_f(p) + p^{k−1} +
  p^{k−2}`; Kohnen and Zagier (1981) `[memory]`. Our links: the `D = −4` theta lift of 1.176 meets Mathlib's
  `S₁₈ = ℂ·ΔE₆` and TauCeti's level-one Hecke operator; S66's `chi10_two` (`Hub/SpinorFactor`), which took
  `λ(2) = 240` and `τ₁₈(2) = −528` from a script, now has both from Lean. No novelty is claimed.
- **Open.** Kohnen–Zagier in Lean (Petersson norms in half-integral weight on `Γ₀(4)`, the twisted central value,
  adjointness of the lift); `T(n)` for composite `n`; a second witness, so that the lift is seen to be injective.
- **Could parallel.** Fibre: one coefficient `c(4) = −2` of a half-integral weight form fixes the whole weight-18
  eigenform, and through Eichler–Zagier and Maass the Siegel eigenvalues of `χ₁₀`. The Saito–Kurokawa chain
  `χ₁₀ ← φ₁₀,₁ → h → ΔE₆` is now closed in Lean from both ends.

### 1.179 Serre's `ω₂` as a Fontaine–Laffaille object: `#T*(M(u)) = p²` with inertia of exact order `p² − 1`; Tate's uniformization over `ℚ̄_p`, so `E_q[p] ≅ T*(M)` on the curve itself; flagged objects closed under extensions (8 Dec 2026)

- **Status.** Lean, standard axioms, no named inputs. `TauTrack/FontaineLaffaille/{OmegaTwo, TateModel,
  FlagExtension}.lean` and the construction sheet `SerreTateSheet.lean` (header only), on 1.174. Main names:
  `ssModule`, `homSsEquiv`, `ss_hom_rankOne_eq_zero`, `ss_sol_of_root`, `exists_root_of_ss_sol`,
  `exists_root_near_ss`, **`nat_card_hom_ss_cris`**, `omegaTwo`, **`ss_cris_inertia`**, `ss_cris_inertia_snd`,
  **`omegaTwo_pow_succ`**, **`exists_inertia_ss_primitive`**; `algClToCp`, `tateAlgClHom`, `tateAlgClHom_surjective`,
  `tateAlgClHom_galUnits`, **`tateAlgClEquiv`**, **`tateTorsEquiv`**, **`exists_tate_comparison_curve`**,
  `tateTorsEquivOfComplete`, `curveCoord_bijective`, `tateField`, **`exists_tate_comparison_tateField`**,
  **`resSplit_iff_of_tateComparison`**; `subObj`, `pullbackSub`, `IsStrictExact.isStrictExact_pullback`,
  **`HasRankOneFlag.of_isStrictExact`**, `IsStrictExact.exists_comp_eq_of_flag_ends`,
  `HasRankOneFlag.nat_card_hom_cris_of_isStrictExact`. 104 theorems, `#print axioms` rechecked by the main session.
- **Statement.**
  - *`ω₂`.* `M(u) = We₀ ⊕ We₁`, `Fil¹ = We₁`, `φ₀e₀ = e₁`, `φ₁e₁ = ue₀`, `u ≠ 0`, has no rank-one sub-object, and
    its morphisms to the truncated crystalline period `O/p` of 1.148 are the roots of `X^{p²} + cpX` (`c` a
    Teichmüller lift of `u`): every root gives one, every one comes from a root (nonzero roots have valuation
    `1/(p² − 1)`, then Hensel for `X^{p²−1} − 1`), and the `p²` roots stay distinct mod `p`. So `#T*(M(u)) = p²`.
    Inertia acts on `f(e₀)` by `ω₂(σ) = σ(π₂)/π₂`, `π₂^{p²−1} = −p` (TauCeti's Kummer character), on `f(e₁)` by
    `ω₂^p`; `ω₂^{p+1} = ω`, and some `σ ∈ I` acts by a primitive `(p² − 1)`-th root of unity.
  - *Tate over `ℚ̄_p`.* TauCeti's uniformization over complete fields, glued over the complete subfields
    `ℚ_p(x) ⊆ ℚ̄_p` and mapped into `ℂ_p`: `ℚ̄_pˣ/q^ℤ ≃ E_q(ℚ̄_p)`, Galois-equivariant; hence
    `(ℚ̄_pˣ/q^ℤ)[p] ≃ E_q(ℚ̄_p)[p]`, and for `p | v(q)` the comparison `T*(M(1, 1, 1, −k)) ≃ E_q(ℚ̄_p)[p]` with
    `σ` acting by `Point.map σ` on the curve's own points. The same over the splitting field `ℚ_p(μ_p, q^{1/p})` of
    `X^p − q`, with `σ` restricted. `ResSplit σ ↔ p | k` (peu ramifié iff `q` is a `p`-th power up to units).
  - *Extensions.* Sub-objects of FL modules are `φ`-stable submodules with the induced filtration; the pullback of a
    sub-object along `π` sits in strict exact sequences on both sides; if `A` and `B` have rank-one flags of lengths
    `m`, `l` and `0 → A → E → B → 0` is strict exact, `E` has one of length `m + l` and `#T*(E) = p^{m+l}`.
- **Not in Lean.** Serre–Tate (good ordinary reduction): sheet only; the comparison of `M(u)` with a supersingular
  curve's `E[p]`; abelianness of the FL category and full faithfulness of `T*`. `[DecidableEq]` instances on
  `ℚ̄_p`, `ℂ_p` and `tateField` are carried as hypotheses (from TauCeti's point API; satisfiable classically).
- **Classical link.** Serre (1972) §1: fundamental characters of level 2, `ω₂` on a supersingular `E[p]`; Tate
  (1959), Silverman *Advanced Topics* V: `E_q(K̄) ≅ K̄ˣ/q^ℤ`; Serre (1987) §2.4: peu and très ramifié; Fontaine and
  Laffaille (1982): sub-objects and extensions `[memory]`. Our links: `ω₂` counted on 1.148's truncated period by
  a degree-`p²` root count; the uniformization descended from complete subfields to `ℚ̄_p`. No novelty is claimed.
- **Open.** Supersingular `E[p] ≅ T*(M(u))` through the formal group (`[p](T)` of height 2, Newton polygon slope
  `1/(p² − 1)`), first for `E_i` at `p ≡ 3 (mod 4)`; Serre–Tate for good ordinary reduction (connected–étale sequence
  from `kerReduction`, the unit root); Frobenius on `M(u)`.
- **Could parallel.** Fibre: the roots of `X^{p²} + cpX` and those of `[p](T)` for a height-2 formal group have the
  same Newton polygon, one slope `1/(p² − 1)`; the FL object is the Newton polygon's linear model.

### 1.180 The real period for `Δ > 0` is twice the least real lattice point (37a1: `Ω = 2ω`, globally minimal); `Ш(11a1)[5] = 0` reduced to `#Sel_φ̂(11a1)·#Sel_φ(11a3) ≤ 5` (8 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/Szpiro/{RealPeriodPositive, ShaFive11}.lean`, on 1.177. Main names:
  `cubic_reP_half`, `image_reP_Ioo`, `setLIntegral_Ioi_inv_sqrt_cubic`, `disc_eq_of_root`,
  **`realPeriod_eq_two_mul_of_lattice`**, `realPeriod_baseChange_eq_two_mul`, **`exists_real_period`**,
  `exists_isRealPeriod_periodLattice`, `Δ_E37Q`, `isGlobalMinimal_E37Q`, **`exists_minimalRealPeriod_E37Q`**;
  `card_selmerGroup_eq_card_mul_card_torsionBy`, **`card_selmerGroup_degree_le`**, `card_point_curve11a3`,
  `card_selmerGroup_five_E11Q`, **`torsionBy_sha_five_E11Q_iff`**, `torsionBy_sha_five_E11Q_of_card_selmerGroup`,
  `birchSwinnertonDyer_11a1_of_selmer`. 28 theorems, `#print axioms` rechecked by the main session.
- **Statement.**
  - TauCeti's `realPeriod` is `2∫_{Ψ₂² > 0} dx/√Ψ₂²` (both branches `±y`). For a lattice with real `g₂`, `g₃` and
    real points `ℤω`, `e = ℘(ω/2)` is a root of the cubic, `℘` maps `(0, ω/2)` onto `(e, ∞)` (intermediate values,
    `℘′ ≠ 0`), and `∫_e^∞ dX/√(4X³ − G₂X − G₃) = ω/2`. For `Δ > 0` the egg and the outer branch contribute equally
    (TauCeti's Möbius substitution, after `G₂³ − 27G₃² = (12e² − G₂)²(G₂ − 3e²)` gives the other roots), so
    `realPeriod = 2ω`. The real points of a lattice with real invariants are always `ℤω` (conjugation-stable and
    discrete). For 37a1: `Δ = 37`, globally minimal, `Ω = 2ω` with `ω` supplied.
  - Descent: `#Sel_m = #(E(ℚ)/mE(ℚ))·#Ш[m]`; `#Sel_{deg φ}(E) ≤ #Sel_φ·#Sel_φ̂` for a separable isogeny. With
    Vélu's `φ : 11a3 → 11a1` (kernel `ℤ/5`) and `#11a3(ℚ) = 5`: `Ш(11a1)[5] = 0 ↔ #Sel₅(11a1) = 5`, and
    `#Sel_φ̂(11a1)·#Sel_φ(11a3) ≤ 5` implies it. BSD for 11a1 then needs that bound and `Ш[p] = 0` for `p = 3` and
    `p ≥ 7`.
- **Named input.** `#Sel_φ̂(11a1)·#Sel_φ(11a3) ≤ 5`: finite Galois cohomology with local conditions, no `Ш` in it;
  true (classically `1` and `5`). Route: `ker φ̂ ≅ μ₅` (Weil pairing), `H¹ = ℚˣ/ℚˣ⁵`, unramified outside `{5, 11}`,
  the condition at 11 trivial by Schaefer's formula (`c₁₁ = 5`, `1`), and 5 not a fifth power mod 11; for `Sel_φ`,
  the unramified line at 5 (ordinary, étale kernel).
- **Classical link.** Cremona, *Algorithms* §3.7; Silverman, *Advanced Topics* V.2: the real period; Silverman X.4,
  Schaefer and Stoll (2004): descent by isogenies `[memory]`. Our links: the lattice-to-integral bridge of 1.177
  extended to the outer branch; TauCeti's Selmer framework met with the corpus's Mordell–Weil groups at conductor 11.
  No novelty is claimed.
- **Open.** The Selmer bound (route above); `Ш[3]` (no rational 3-isogeny; a full 3-descent); `Ш[p]`, `p ≥ 7`;
  the Atkin–Swinnerton-Dyer congruences.
- **Could parallel.** Fibre: for `Δ > 0` the lattice is rectangular, `ℤω ⊕ ℤω′` with `ω′` imaginary, and the two
  branches of `E(ℝ)` are the images of the lines `Im z = 0` (outer) and `Im z = |ω′|/2` (egg), each of real length
  `ω`; that doubling is the factor 2 between `Ω` and `ω` in BSD for 37a1 (rectangularity not proved in Lean).

### 1.181 The Atkin–Swinnerton-Dyer congruences `a(pn) ≡ a_p a(n) (mod p)` from a formal point: the Cartier operator acts on the invariant differential by the Hasse invariant (8 Dec 2026)

- **Status.** Lean, standard axioms, no named inputs. `TauTrack/Szpiro/AtkinSwinnertonDyer.lean`, on 1.177's
  `CartierHasse`. Main names: `cartier` (`Σ_m [q^{pm+r}]F·q^m`), **`cartier_mul_expand`**, `cartier_mul_pow`,
  `cartier_pred_theta_add`, `cartier_zero_theta`, **`cartier_zero_pow_pred_mul_theta`**, `cartier_pred_term`,
  **`cartier_pred_eq`**, `cartier_pred_eq_frobeniusTrace`, **`coeff_mul_sub_one_eq`**. 15 theorems, `#print axioms`
  rechecked by the main session.
- **Statement.** Over `𝔽_p`, `p` odd, with `A, B, h` as in 1.177 (`A(0) ≠ 0`, `B² = 4A³ + b₂A²q² + 2b₄Aq⁴ + b₆q⁶`,
  `θA − 2A = hB`; `h(0) = 1` is not needed): `C(F·G(q^p)) = C(F)·G`, so `C(G^p ω) = G·C(ω)`; exact differentials are
  killed; `C(A^{p−1}dA) = dA` (lift to `ℤ⟦q⟧`, `Ã^p = Ã(q^p) + pR`, differentiate, cancel `p`); only the
  `k = p − 1` term of `B^{p−1}(θA − 2A)` survives. Hence `C(ω) = Hω` with `H = [x^{p−1}]P^{(p−1)/2} = a_p`, that is
  `[q^{p(n+1)−1}]h = a_p·[qⁿ]h` for every `n`: with `h = Σ a(n)q^{n−1}`, `a(pn) ≡ a_p a(n) (mod p)`. 1.177 is
  `n = 0`.
- **Classical link.** Cartier (1957), Manin (1961): `C(ω) = Hω`; Atkin and Swinnerton-Dyer (1971): the congruences;
  Honda (1968): their formal-group form `[memory]`. Our links: the power-series model of a formal point (1.177), the
  extraction identity `C(F·G(q^p)) = C(F)G`, and the `ℤ⟦q⟧` lift for `C(A^{p−1}dA) = dA`. No novelty is claimed.
- **Open.** The corollary for 11a1 through `relZ`; the Selmer bound of 1.180, whose missing pieces are (a) a rational
  kernel point of Vélu's isogeny as a point (TauCeti's `Isogeny.ker` is on the function field), (b) the Kummer
  identification `H¹(ℚ, E[φ̂]) ≅ ℚˣ/ℚˣ⁵` compatible with restriction to completions, (c) Schaefer's formula at
  `ℚ₁₁` and `ℚ₅` (base change, minimal models over `ℤ_ℓ`, `c₁₁ = 5` and `1`). A route for the second half by
  TauCeti's orthogonality bound with `S = {5, 11}` gives `#Sel_φ(11a3) ≤ 5·#Sel_φ̂(11a1)`, so both halves rest on
  `Sel_φ̂(11a1) = 0`.
- **Could parallel.** Fibre: `C(ω) = Hω` is the mod-`p` shadow of the Frobenius on `H¹_dR`; read on the Eichler
  integral of 1.173 it is the Hecke operator `U_p ≡ T_p (mod p)`, so the congruences are Hecke's recursion seen
  through the Cartier operator.

### 1.182 The `H⁴` Tate classes of `E_i² × E_ρ²` under the genuine `ℓ`-adic action on `⋀⁴V_ℓ`: ranks 18, 14, 14, 12, 11; `D₄`, `D₃` as graph divisors with characters `χ₋₄`, `χ₋₃`; inertia invariants of dimension 20 at 2 and 3 (8 Dec 2026)

- **Status.** Lean, standard axioms. `TauTrack/HodgeRho/{WedgeMonomial, CMEigenbasis, FourfoldGalois,
  GraphDivisors, InertiaInvariants}.lean`, on 1.175, S43's four curves, `Zeta12`'s `ρ`-graph classes and S75's
  `cycleClass`/`galoisAct`; `scripts/numerics/hrho_badprimes.py` (exact sympy). Main names: `mono_eq_basis`,
  `map_mono_tate`, `exists_eigenbasis`, `exists_eigenbasis_I`, `exists_eigenbasis_R`, `blockAction_galV`,
  `tate4Classes_eq_map`, **`finrank_tate4Classes`**, **`finrank_tate2Classes`**, `galV_D43v`, **`D43v_field`**,
  `galoisAct_classD4`, `galoisActRho_classD3`, **`graph_divisors_chi12`**, `fixed4_eq_map`, `finrank_fixed4`,
  `model_shape`, **`finrank_inertia_two`**, **`finrank_inertia_three`**, `Wc_psi_sq`, `euler_factor_two_three`.
  170 theorems, `#print axioms` rechecked by the main session.
- **Statement.**
  - `V = V_ℓ(E_i)² × V_ℓ(E_ρ)²` with TauCeti's `tateModuleGaloisRepresentation`, base-changed to a field `k`
    containing `i` and `ρ`; `[i]` and `[ρ]` have eigenbases (`exists_eigenbasis`), and in any such basis Galois acts
    block-monomially (TauCeti: `det = χ_ℓ`). On Mathlib's `⋀⁴V` the Tate span cut by `⋀⁴σ x = χ_ℓ(σ)²x`,
    `σ ∈ Gal(ℚ̄/F)`, has dimension 18, 14, 14, 12, 11 for `F = ℚ(ζ₁₂)`, `ℚ(i)`, `ℚ(ρ)`, `ℚ(√3)`, `ℚ`; on `⋀²V`:
    8, 7, 7, 6, 6. So 1.175's sign model is the genuine action.
  - `D₄ = Γ_i − [E × 0] − [0 × E]` on `E_i²` has class `T_ℓ[i]` in `End`, `D₃ = Γ_ρ − Γ_ρ̄` on `E_ρ²` has class
    `1 + 2T_ℓ[ρ]` (`√−3`); both change sign under complex conjugation, with characters `χ₋₄` and `χ₋₃`, and
    `χ₋₄χ₋₃ = 1` exactly on `Gal(ℚ̄/ℚ(√3))` (`√3 = i(1 + 2ρ)`). In `⋀⁴V`, `D₄·D₃` is a nonzero Tate class over
    `ℚ(√3)` and over none of `ℚ(i)`, `ℚ(ρ)`, `ℚ`.
  - For any `I ⊆ Gal(ℚ̄/ℚ)` with (i) `χ_ℓ = 1` on `I`, (ii) the good curve's representation trivial on `I`, (iii) some
    `σ ∈ I` moving `i` (at 3: `ρ`), (iv) some `σ ∈ I` fixing it with eigenvalue `≠ ±1`: `dim (⋀⁴V)^I = 20`. The
    `Ψ²` monomials have no invariants. 1.169's factor `(1 − p²X)¹¹(1 + p²X)³(1 − p⁴X²)³ = (1 − p²X)¹⁴(1 + p²X)⁶`
    has degree 20; the script finds `det(1 − X·Frob | (⋀⁴V)^I)` equal to it at 2 and 3 in exact arithmetic (`Q₈`
    and dicyclic models of inertia).
- **Not in Lean.** That the Tate span is the whole `χ_ℓ²`-isotypic part for `G_K` (independence of the CM
  characters); properties (i)–(iv) for the actual inertia groups at 2 and 3 (inertia subgroups of `Gal(ℚ̄/ℚ)`,
  Néron–Ogg–Shafarevich for TauCeti's Tate module); the Frobenius split `14 × p²`, `6 × (−p²)`; the identification of
  the graph (`Hom`) picture with `⋀²` (Weil pairing, `V ⊗ V ≅ End(V)(1)`); the Rankin–Selberg object `L(f₁₆ ⊗ f₂₇)`.
- **Classical link.** Deuring: the CM eigenline decomposition; Weil, Lang: `NS(E × E) = ℤ² ⊕ End(E)` through graphs;
  Tate (1965), Pohlmann (1968): Tate classes of CM abelian varieties; Serre and Tate (1968), Néron–Ogg–Shafarevich,
  SGA 7 IX: inertia invariants and the bad Euler factor `[memory]`. Our links: Mathlib's exterior-power basis with
  block-monomial maps acting by signed permutations; S43's four curves and S75's cycle classes as the divisors. No
  novelty is claimed.
- **Open.** As in "Not in Lean"; the first is the step that makes the ranks the full Tate conjecture count.
- **Could parallel.** Fibre: at a good prime all 70 monomial lines of `⋀⁴V` contribute to the Euler factor; at 2 and 3
  a finite group (`Q₈`, dicyclic of order 12) acts on the eight fermion modes of 1.175 by signed permutations, and
  the Euler factor sees only its 20 invariant combinations, among which the `Ψ²` monomials are not. The diagonal part
  of inertia alone would leave 26.

### 1.183 Shimura equivariance for every `T(n)`; Kohnen's isomorphism at `λ = 9, 11` (`φ₁₂,₁ ↦ −81920·ΔE₁₀`); the central value `L(f ⊗ χ_D, k)` as a rapidly convergent series with root number `+1`; Petersson norms on `Γ₀(4)`; Kohnen–Zagier at `D = −4` stated (8 Dec 2026)

- **Status.** Lean, standard axioms, no named inputs. `TauTrack/ShimuraKohnen/{LiftHeckeN, LiftWitnessTwelve,
  TwistCentral, PeterssonNorms}.lean`, on 1.178, S75's `TwistFricke` and TauCeti's `frickeCompletedL`,
  `peterssonInnerFd`; `scripts/numerics/shk_kz_constant.py` (floats printed, not asserted). Main names:
  **`heckeTAt_mul_eq_sum`**, `kohnenTN_mul_of_coprime`, `liftLin_kohnenTN`, **`heckeT_shkCusp_n_of_eigen`**,
  **`liftLin_nine_bijective`**, **`liftLin_eleven_bijective`**, `hecke_chiTwelve_two`, `hecke_chiTwelve_three`,
  `normalizedFricke_twistOne`, **`twistOne_chiD_functional_equation`**, **`L_twistOne_chiD_center`**,
  `differentiable_L_deltaE6_chiNeg4`, `functional_equation_deltaE6_chiNeg4`, `L_deltaE6_chiNeg4_nine`, `plusPet`,
  `setIntegral_petNorm_eq_of_isFundamentalDomain`, **`plusPet_pos`**, `petOne_eq_peterssonInnerFd`, `petOne_pos`;
  the statement `KohnenZagierMinusFour` (a `def`, used nowhere as a hypothesis). 147 theorems, `#print axioms`
  rechecked by the main session.
- **Statement.**
  - Hecke's rule `T(m)T(n) = Σ_{d | (m,n)} d^{k−1}T(mn/d²)` as operators; `T(m²n²) = T(m²)T(n²)` on the plus
    space for coprime `m`, `n`; so the lift intertwines `T(n²)` with `T(n)` for every `n`.
  - `φ₁₂,₁` gives a plus form of weight 23/2 lifting to `−81920·ΔE₁₀`; the lift is an isomorphism
    `S⁺_{λ+½} ≅ S_{2λ}` at `λ = 9` and `λ = 11` (both lines). The Saito–Kurokawa eigenvalues of `χ₁₂`, `2784` and
    `107352` (`= τ₂₂(p) + p¹¹ + p¹⁰`), are derived.
  - For every level-one cusp form of weight `2n + 2` and fundamental `D` with `(−1)^{n+1}·sign D = 1`:
    `W_{D²}(f ⊗ χ_D) = χ_D(−1)(f ⊗ χ_D)`, root number `+1`, and
    `L(f ⊗ χ_D, n + 1) = 2(2π/|D|)^{n+1}/n!·Σ_j χ_D(j)a_j G_n(2πj/|D|)` with `G_n` an incomplete gamma integral. For
    `ΔE₆ ⊗ χ₋₄`: entire, functional equation, and `L(9) = 2(π/2)⁹/8!·Σ_j χ₋₄(j)τ₁₈(j)G₈(πj/2) ≈ 1.70646`.
  - `⟨h, h⟩ = 4^{−(k−½)}∫_𝒟(|h₀|² + |h₁|²)v^{k−½}dμ` equals Kohnen–Zagier's normalisation (six cosets of `Γ⁰(4)`),
    is independent of the fundamental domain and positive for `h ≠ 0`; `⟨f, f⟩` agrees with TauCeti's.
  - `KohnenZagierMinusFour`: `c(4)²/⟨h, h⟩ = (8!/π⁹)·2¹⁷·L(ΔE₆ ⊗ χ₋₄, 9)/⟨ΔE₆, ΔE₆⟩`. The script integrates both
    norms over `𝒟` (`4.594736·10⁻⁶`, `6.074966·10⁻¹¹`): the two sides agree to `10⁻¹⁴`.
- **Not in Lean.** Kohnen–Zagier itself: (c) adjointness of the lift (Fubini on `𝒟 × 𝒟`; needs the kernel bound
  explicit in `z`, `|ΔE₆| ≤ Ce^{−2πy}` on `𝒟`, joint continuity of the kernel) and (d) the unfolding of `⟨f, K⟩`
  to `L(f ⊗ χ₋₄, 9)` (Zagier's `f_{k,D}`); `L(ΔE₆ ⊗ χ₋₄, 9) ≠ 0` (needs tail bounds).
- **Classical link.** Hecke (1937): the multiplication rule; Shimura (1973), Kohnen (1980): equivariance and the
  isomorphism; Maass, Andrianov, Zagier: Saito–Kurokawa; Atkin and Li (1978): Fricke eigenvalues of twists;
  Cremona, Dokchitser (2004): central values as series; Kohnen and Zagier (1981) `[memory]`. Our links: the corpus's
  `T(p²)` chain with TauCeti's Hecke operators; S75's `TwistFricke`; the diagonal of 1.164's pairing as the
  Petersson norm. No novelty is claimed.
- **Open.** (c), (d) as above; then Kohnen–Zagier at `D = −4` for the witness, and the non-vanishing.
- **Could parallel.** Fibre: the central value is a sum of `τ₁₈(j)` against one incomplete gamma kernel, the same
  shape as Lerch's formula (row 8) and the rank series for 37 and 389 (row 3): a rapidly convergent kernel sum
  bounded in exact arithmetic would give `L(ΔE₆ ⊗ χ₋₄, 9) ≠ 0` as it gave `L′(37a1, 1) ≠ 0`.

### 1.184 Eichler–Shimura for 37a1 by Honda's formal-group route: `Traces37` proved, so modularity of 37a1 and the rank clause of BSD in rank one hold unconditionally (8 Dec 2026)

- **Status.** Lean, standard axioms, no named inputs. `TauTrack/BSDLadder/{FormalEichlerShimura, EichlerShimura37,
  X0ThirtySevenCurve, X0ThirtySevenShells}.lean`, on 1.149, 1.161, S52's lattices A–D and TauCeti's formal groups
  (`Logarithm`, `FunctionalEquation`, `exists_coeff_eq_pow_mul_of_subst`, `Isogeny/Frobenius/Charpoly`). Main names:
  **`FormalES.frobeniusTrace_eq_of_subst_log`**, `frobenius_frobenius_applyPoint`, `zsmul_ne_zero`,
  `satisfiesFunctionalEquation_lser`, `relZ37`, `BP_sq`, `wP_eq`, `derivative_zP`, **`subst_log_zP`**, `even_c37`,
  `frobeniusTrace_curve37a1_of_odd`, **`traces37`**, **`modularity_E37Q`**, `modularity37E`,
  **`analyticOrderAt_eq_finrank_E37Q`**, `analyticOrderNatAt_eq_one_E37Q`, `exists_isContinuationOn_univ_E37Q`.
  140 theorems, `#print axioms` rechecked by the main session.
- **Statement.**
  - *Generic (Honda).* Let `W` over `ℤ_p` have good reduction, `z = q + … ∈ ℤ_p⟦q⟧`, and `log_W(z) = Σ b_n qⁿ/n` where
    `b` satisfies the Hecke relations of an integer `a` at `p`: `b(pm) = a·b(m)` for `p ∤ m` and
    `b(p²m) = a·b(pm) − p·b(m)`. Then `a_p(W̃) = a`. In the formal group, `u = z(q^{p²}) − (a·z(q^p) − p·z)` has
    logarithm `p·Σ_{p∤n} b_n qⁿ/n`, so `u ≡ 0 (mod p)` (TauCeti's functional-equation lemma: the Hecke relations are
    Hazewinkel's functional equation with `s₁ = a/p`, `s₂ = −1/p`); mod `p`, `z(q^p) = z^p` is Frobenius, and
    `π² − a_pπ + p = 0` on formal points (TauCeti's characteristic polynomial) with no torsion gives `a = a_p`. No
    Hasse bound or Hecke bound is used.
  - *At 37.* Mazur and Swinnerton-Dyer's parametrization `X₀(37)⁺ → 37a1` written in theta series of S52's
    lattices: `x = G/f²`, `2y + 1 = H/f⁴`, with `G = (−9θ_A² + 11θ_Aθ_B + 3θ_Aθ_C − θ_B² + 3θ_Bθ_C − 3θ_C²)/4`,
    `H = f·ϑG − 2G·ϑf`; the curve's equation is the weight-16 identity `H² = f²(4G³ − 4Gf⁴ + f⁶)` on `Γ₀(37)` (Sturm:
    coefficients to 50, theta shells by kernel decision in small blocks). Over `ℤ_p`: `B² = 4A³ − 4Aq⁴ + q⁶`, the
    `w`-equation, `dz/dq = h(1 − 2w + 2zw)` and `log_E(z) = Σ a_n qⁿ/n`. With the Hecke relations of `newform37`
    (1.149) and `a_p ∈ ℤ` (`c(p)² = 2c(p²) + 4p`), `a_p(37a1) = a_p(f)` for odd `p ≠ 37`; `p = 2` by point count.
    Hence `L(E, s) = L(f, s)`, an entire continuation, and every continuation through 1 has order `1 = rank E(ℚ)`.
- **Classical link.** Eichler (1954), Shimura (1958); Honda (1968, 1970): formal groups of modular curves;
  Hazewinkel: the functional-equation lemma; Mazur and Swinnerton-Dyer (1974): `X₀(37)`; Silverman V.2.3.1: the
  characteristic polynomial of Frobenius `[memory]`. Our links: the parametrization in theta series of S52's
  lattices; the Hecke recursion read as Hazewinkel's functional equation. This is 1.170's formal-group route; the
  Hecke-bound route fails at 37 (`C = 2πe·sup y|f| ≈ 2.82 > 1`). No novelty is claimed.
- **Open.** BSD's leading coefficient for 37a1 (`Ω = 2ω` from 1.180, the regulator of `(0, 0)`, `Ш` as input); the
  generic theorem at 389 once a parametrization's logarithm identity is proved; 11a1 by the same route as a check.
- **Could parallel.** Fibre: 1.177 and 1.184 read the same object, an integral `q`-parametrization, two ways: mod
  `p` through the Cartier operator (needing bounds and a congruence), and in the formal group through Hecke's
  recursion as a functional equation (needing nothing more). The second is the Eichler integral of 1.173 as a
  formal logarithm.

### 1.185 Supersingular `E[p] ≅ T*(M(ū))` through the formal group, for `E_i` at every `p ≡ 3 (mod 4)`; in ordinary reduction `Ê[p]` embeds in `T*(M₁(−ā⁻¹))` as `ω ⊗ unr(ā⁻¹)` (8 Dec 2026)

- **Status.** Lean, standard axioms, no named inputs. `TauTrack/FontaineLaffaille/{SupersingularFormal,
  SupersingularCurve, OrdinaryFormal}.lean`, on 1.179. Main names: `exists_pSeries_eq`, **`norm_tParam_of_torsion`**,
  `exists_formalPointHom_eq_of_torsion`, `exists_xi_near`, **`exists_ss_comparison`**,
  `exists_inertia_torsion_order`, `isSupersingular_curveX3SubX_zmod`, **`exists_ss_comparison_curveX3SubX`**,
  **`exists_inertia_torsion_order_curveX3SubX`**; `exists_pSeries_eq_ord`, `norm_tParam_of_torsion_ord_algCl`,
  `exists_beta_near`, `conn_add_algCl`, `ordConn`, **`exists_ord_comparison`**, `ordConn_inertia`,
  **`ordConn_arithFrob`**, `isOrdinary_curveX3AddX_five`. 100 theorems, `#print axioms` rechecked by the main session.
- **Statement.**
  - *Supersingular.* For `E/ℤ_p` with supersingular reduction, every nonzero `p`-torsion point is a formal point with
    `‖t‖^{p²−1} = ‖p‖` and `a·t^{p²−1} ≡ −p` (`a` the `T^{p²}` coefficient of `[p]`), and lies within `‖α‖` of a
    root of `X^{p²} + cpX`. So `E[p] = Ê[p]` and there is an additive bijection `T*(M(ū)) ≃ E[p](ℚ̄_p)`, `ū = ā⁻¹`,
    commuting with all of `G_{ℚ_p}`; some inertia element acts with exact order `p² − 1` (Serre's `ω₂`). For
    `E_i : y² = x³ − x` at every `p ≡ 3 (mod 4)` (`a_p = 0` by the character sum, Deuring).
  - *Ordinary.* `[p] = pT + pT²A + aT^p + T^{p+1}B` with `p ∤ a`; connected `p`-torsion has `‖t‖^{p−1} = ‖p‖`
    and lies near `πβ` (`π^{p−1} = −p`, `β^{p−1} ≡ a⁻¹`); it forms a subgroup `Ê[p]` that embeds, Galois-equivariantly,
    in `T*(M₁(−ā⁻¹))` on the wild period, so `#Ê[p] ≤ p`; inertia acts by `ω`, arithmetic Frobenius lifts by
    `ā⁻¹`. Witness: `y² = x³ + x` at 5 (`a₅ = 2`).
- **Not in Lean.** `ū = −1` for `E_i` (`[p] = −Frob²` when `a_p = 0`); `#Ê[p] = p`; the étale quotient
  `E[p]/Ê[p]` (unramified, Frobenius by the unit root); `ā = ā_p`, i.e. the `T^p` coefficient of `[p]` is the Hasse
  invariant; Frobenius on `M(u)`; the Serre–Tate extension class.
- **Classical link.** Serre (1972) Prop. 12 and §1.11: `ω₂` in supersingular reduction, `ω` on the connected part in
  ordinary reduction; Lubin and Tate (1966): the Newton polygon of `[p]`; Fontaine and Laffaille (1982); Deuring
  (1941) `[memory]`. Our links: 1.179's `ω₂` object and nearest-root comparison; 1.148's wild period for the rank-one
  part. No novelty is claimed.
- **Open.** As in "Not in Lean". Lane E's `CartierHasse` (`a_p ≡ [T^{p−1}]` of the invariant differential) and
  lane D's `FormalEichlerShimura` (Frobenius on formal points, `π² − a_pπ + p = 0`) are the natural bridges for
  `ā = ā_p` and `ū = −1`.
- **Could parallel.** Fibre: the slope of the Newton polygon of `[p]`, `1/(p − 1)` or `1/(p² − 1)`, is the level of
  the fundamental character, the same number that 1.179's FL objects carry as the degree of their root equation.

### 1.186 The 5-isogeny descent on `X₀(11)`: `Sel_φ̂(11a1) = 0`, `#Sel_φ(11a3) = 5`, `Ш(11a1)[5] = 0`; BSD for 11a1 from `Ш[3] = 0` and `Ш[p] = 0` (`p ≥ 7`) (8 Dec 2026)

- **Status.** Lean, standard axioms (151 theorems rechecked by the main session). Two named inputs remain, both
  only in the final theorem: `Ш(11a1)[3] = 0` and `Ш(11a1)[p] = 0` for `p ≥ 7` (true, Ш(11a1) = 0 classically; no
  witness in Lean). Round 8's Selmer hypothesis is now the theorem `card_selmerGroup_mul_le`. Files
  `TauTrack/Szpiro/{AtkinSwinnertonDyer11, KernelPoint11, KummerDual11, Places11, Differential11, Tamagawa11,
  LocalCondition11, Reduction11, SelmerDual11, RelaxedDual11, StrictSelmer11, SelmerBound11}.lean`. Main names:
  `newform11_mul_modEq`, `pointMap_phi11_A₀`, `weilDualEquiv`, `h1LocalWeilDual_kerRes_eq_kummerMap`,
  `pullbackDifferential_phi11`, `five_dvd_of_pow_five_eq`, **`selmerGroup_dual_phi11_eq_bot`**,
  **`shafarevichTateGroupKer_dual_phi11_eq_bot`**, `natCard_relaxedSelmerDual`, `strictSelmer_eq_bot`,
  **`natCard_selmerGroup_phi11`**, **`card_selmerGroup_mul_le`**, **`torsionBy_sha_five_E11Q`**,
  **`birchSwinnertonDyer_11a1`**.
- **Statement.** Let `φ : E₃ = 11a3 → E₁ = 11a1` be Vélu's 5-isogeny with kernel `⟨(0, 0)⟩ ≅ ℤ/5`, so that
  `E₁[φ̂] ≅ μ₅` by the Weil pairing.
  - *Dual side.* A class in `Sel_φ̂(E₁)` is a Kummer class `5^i·11^j` (unramified outside `{5, 11}`, trivial class
    group). The local condition at 11 is trivial, so `5^i·11^j` is a fifth power in `ℚ₁₁`: the valuation gives
    `5 ∣ j`, and the residue field gives `5 ∣ i` (in `𝔽₁₁` the fifth powers are `±1`, and `5` has order 5). Hence
    `Sel_φ̂(E₁) = 0` and `Ш(E₁)[φ̂] = 0`.
  - *Primal side.* The strict Selmer group of `φ` is 0 (Minkowski: no unramified cyclic quintic extension of `ℚ`).
    The orthogonality bound with `S = {5, 11}` gives `#Sel_φ ≤ 5`, and `E₁(ℚ) = ℤ/5` injects, since
    `φ(E₃(ℚ)) = 0`. Hence `#Sel_φ(E₃) = 5` and `Ш(E₃)[φ] = 0`.
  - *Together.* `#Sel_φ̂ · #Sel_φ ≤ 5`, so `Ш(11a1)[5] = 0`. With `Ш[2] = 0` (Vélu at 2, `Velu11`), modularity,
    Manin's lattice and rank 0, BSD for 11a1 follows from `Ш[3] = 0` and `Ш[p] = 0` for `p ≥ 7`.
  - *Local data.* `c₁₁(11a1) = 5` (split `I₅`), `c₁₁(11a3) = 1`, `c₅ = 1` for both; `φ*ω₁ = ω₃`; the Kummer
    ratios are 5 at 11 and 1 at 5.
  - *Atkin–Swinnerton-Dyer at level 11.* `a(pm) ≡ a(p)a(m) (mod p)` for `p ≥ 7`.
- **Not in Lean.**
  - `Ш[3]` and `Ш[p]` for `p ≥ 7`.
  - The exact local indices: only the upper bounds `≤ 25` at 11 and `≤ 5` at 5, which is all the bound needs.
  - The dual constant `α_φ̂ = 5`.
  - Item 0 at `p = 2, 3, 5`.
- **Classical link.** The 5-isogeny descent on `X₀(11)` (Cassels 1965; Fisher 2001 `[memory]`); Mazur (1977): `⟨A⟩`
  is the rational cuspidal subgroup of `X₁(11)`, and `μ₅` is the Shimura subgroup of `J₀(11)`; Schaefer (1996)
  `[memory]` for the local Kummer ratio; Cassels' Selmer-ratio formula, which agrees with
  `#Sel_φ/#Sel_φ̂ = 5`; the 5-part of BSD, `L(E₁, 1)/Ω = 1/5 = #Ш·5/5²`. Our links reaching classical
  results:
  - S56's 27a1 descent made generic (the explicit `H¹` maps, the unramified classes, Minkowski's
    `eq_one_of_forall_inertia`);
  - Velu11's `phi11`, S52's Mordell–Weil counts and round 8's descent sequences;
  - TauCeti's orthogonality bound, Tate algorithm and `finiteKummerRatio_eq_of_isMinimal`, fed by our `φ*ω₁ = ω₃`;
  - the Cartier/Hasse lane (1.177, 1.181) for the congruences.

  No novelty is claimed.
- **Open.**
  - `Ш(11a1)[3]` and `Ш[p]` for `p ≥ 7`. Classically these come from Kolyvagin's Euler system of Heegner points
    with Gross–Zagier, or a full 3-descent for `p = 3`. Whether to attempt them is the owner's question, together
    with the Gross–Zagier step for 37a1 (1.184).
  - Round 8's `ShaFive11.card_point_curve11a3` duplicates `S52.card_point_curve11a3`.
- **Could parallel.** Fibre: the one arithmetic input is that 5 is not a fifth power mod 11. Equivalently, 11 does
  not split completely in `ℚ(ζ₅, 5^{1/5})`. The descent has the shape of S56's 3-isogeny descent for `Ш(27a3)[3]`
  (`S56/Sha27Three*`): a `μ_ℓ` kernel on one side, a constant kernel on the other, and Minkowski for the strict
  group. There `ℓ = 3`, with cube roots; here `ℓ` is the Eisenstein prime 5 of level 11.

### 1.187 `L(ΔE₆ ⊗ χ₋₄, 9) > 0` with no Hecke or Deligne bound; the Shintani–Kohnen lift is adjoint to `Φ*` on the fundamental domain; Kohnen–Zagier at `D = −4` from the holomorphy of `Φ*f` and one Fourier coefficient (8 Dec 2026)

- **Status.** Lean, standard axioms (89 theorems rechecked by the main session).
  - Files: `TauTrack/ShimuraKohnen/{CentralNonvanishing, LiftAdjoint}.lean` and
    `scripts/numerics/shk_adjoint_constant.py`.
  - Main names: `dE6_eq_LD`, `norm_dE6_le`, `Gint_eight`, **`L_deltaE6_chiNeg4_nine_pos`**,
    `L_deltaE6_chiNeg4_nine_ne_zero`, `majK_le`, `tsum_gauss3_le`, `kerC_le`, `exists_norm_cuspForm_le_exp`,
    `continuous_twKer_prod`, `adjMu`, **`lift_adjoint`**, `exists_hMu_eq_smul_hTen`, `shkLift_hTen_eq`,
    **`kohnenZagierMinusFour_of_adjoint`**.
  - The last theorem is conditional. It takes two hypotheses, both open, with no witness yet:
    - (H) some `G ∈ S⁺_{19/2}` has components `adjMu 9 0 ΔE₆` and `adjMu 9 1 ΔE₆`; this is the holomorphy of
      `Φ*f`;
    - (D) `c_G(4) = 2⁹·8!/π⁹ · L(ΔE₆ ⊗ χ₋₄, 9)`.

    Neither contains the conclusion, and both are classically true. The numerical check below supports their
    joint consistency. `KohnenZagierMinusFour` (1.183) is used nowhere as a hypothesis.
- **Statement.**
  - *Central value.* `E₄`, `E₆` to `q⁷⁵` (checked against `σ` by `decide +kernel`), `E₄³ − E₆² = 1728Δ`, hence
    Ramanujan's `τ(n)` for `n ≤ 75` and the coefficients of `ΔE₆` by exact convolution. In the smoothed series of
    1.183 at the centre, the `j = 1` term is at least 666, the terms `3 ≤ j ≤ 75` total at most 413 (exact `ℚ`),
    and the tail is at most 1. So `L(ΔE₆ ⊗ χ₋₄, 9)` is real and positive.
  - *Adjointness.* The theta kernel is bounded on `𝒟 × {Im τ ≥ ½}` by a polynomial in `Im z`, and level-one cusp
    forms decay like `e^{−2πy}`. By Fubini on `𝒟ᵒ × 𝒟ᵒ`:
    `∫_𝒟 Φh · f̄ · y^{2λ} = ∫_𝒟 Σ_μ h_μ · conj((Φ*f)_μ) · v^{λ+½}`, where
    `(Φ*f)_μ(τ) = ∫_𝒟 √v K_μ(τ, z) f(z) y^{2λ} dμ`.
  - *Kohnen–Zagier, conditional.* `S⁺_{19/2} = ℂh` componentwise and `Φh = −4096·ΔE₆` (1.178), so (H) and (D)
    give `c(4)²/⟨h, h⟩ = (8!/π⁹)·2¹⁷·L(ΔE₆ ⊗ χ₋₄, 9)/⟨ΔE₆, ΔE₆⟩`.
- **Not in Lean.** Stage (d), the unfolding that computes the `e(τ)` coefficient of `(Φ*f)₀` as
  `b·e^{−2πv}`, `b = 2⁹·8!/π⁹·L(f ⊗ χ₋₄, 9)`, is done by hand. The steps:
  - the `u`-integral keeps discriminant 16;
  - the four classes `[0, 4, c]` carry `χ₋₄(c)`, and `Σ_c χ₋₄(c)e(−nc/4) = −2iχ₋₄(n)`;
  - the Gaussian cancels `√v`;
  - the Mellin contour turns through `i⁹`.

  Only three seed lemmas of it are in Lean. `shk_adjoint_constant.py` checks that `(b/c(4))·∫_𝒟(|h₀|² + |h₁|²)
  v^{19/2}` equals `−4096⟨f, f⟩` to `1 + 10⁻¹⁴`. (H) is not in Lean.
- **Classical link.**
  - Ramanujan's table of `τ` (1916) and `E₄³ − E₆² = 1728Δ`.
  - The adjointness of the Shintani lift: Shintani (1975), Kohnen (1985) `[memory]`.
  - Kohnen and Zagier (1981) §II: `Φ*f = βh`, with `β` read off by unfolding `[memory]`.
  - Waldspurger's theorem, of which this is the level-one, `D = −4` instance.

  Our links reaching classical results: TauCeti's `q`-expansions with exact convolution, for the `τ` table;
  the corpus's exact-`ℚ` tail technique (`finBoundQ`, as for 37a1's `L′`), for positivity; the corpus kernel
  majorant (`majK`, `norm_twKer_le`) made uniform on `𝒟`, for adjointness. No novelty is claimed. Absence of a
  `τ(n)` table and of Poincaré series was checked on 8 Dec, by grep for `τ(5)`, `τ(7)` and `τ(11)` across Mathlib,
  TauCeti, the corpus and morley-smith-formal; TauCeti `NumberTheory/ModularForms` was listed (60 entries).
- **Open.**
  - (d1) The `u`-integral: Fubini on `[0, 1] × 𝒟` with the `kerC` majorant.
  - (d2) Classes of discriminant 16 as `⊔_{c mod 4} [0, 4, c]∘PSL₂(ℤ)`, then unfolding.
  - (d3) The Mellin transform along the ray, which needs decay of `f_χ` in sectors at the cusp 0 (S75's Fricke
    law). Termwise integration fails at the centre.
  - (H). Routes: the Shintani–Niwa differential equation with Stokes; the full Fourier expansion of `Φ*f`; or a
    Poincaré series `P₄ ∈ S⁺_{19/2}`. The last avoids (H): `⟨P₄, Φ*f⟩` unfolds to the coefficient (d), and
    `⟨P₄, Φ*f⟩ = ⟨ΦP₄, f⟩`.
- **Could parallel.** Fibre: one dominant term. As for 37a1's `L′(f, 1) ≠ 0` (1.149), the first term of a smoothed
  central series outweighs everything after it, so non-vanishing needs no bound on coefficients beyond a crude
  polynomial one. On the genus side, the lift and its adjoint are the two faces of one theta kernel on `𝒟 × 𝒟`.

### 1.188 The Tate classes of `H⁴(E_i² × E_ρ²)` ℓ-adically, with no hypothesis: ranks 18, 14, 14, 12, 11 = the pole orders; the bad Euler factor `(1 − p²X)¹⁴(1 + p²X)⁶` at 2 and 3; graph classes through the Weil pairing (8 Dec 2026)

- **Status.** Lean, standard axioms (179 theorems rechecked by the main session).
  - Files: `TauTrack/HodgeRho/{IsotypicFrobenius, LocalFrobenius, LocalInertia, FrobeniusSplit, WeilGraph}.lean`.
  - Main names: `Frob4.bal4`, `isotypic4_eq`, `iota`, `glob`, `glob_rel`, `exists_splitFrob`,
    **`finrank_isotypic4_eq`**, **`finrank_isotypic2_eq`**, `chi_inertia`, `glob_fix`, `tate_fix`,
    `exists_inertia_ne`, `finrank_inertia_two_glob`, `finrank_inertia_three_glob`, `finrank_eigenspace_of_sq`,
    `trace_phiW`, **`frobenius_split_two`**, **`frobenius_split_three`**, `theta_indep`, `theta_map`, `weilK`,
    `weilK_galois`, **`weil_graph_D4`**, **`weil_graph_D3`**.
  - (Discharged in 1.201 by `hdiag_two`, `hdiag_three`.) One named input remained, local property (iv): some `σ`
    in inertia at 2 fixes `i` and has `ρ_i(σ) ≠ ±1`, and
    likewise at 3 with `ρ` and `ρ_ρ`. It is true classically (the inertia image is `Q₈` at 2 and order 6 at 3),
    and does not contain the conclusion. The abstract shape it feeds has the witness `model_shape`
    (InertiaInvariants). It enters only `finrank_inertia_*_glob` and `frobenius_split_*`.
- **Statement.**
  - *Tate classes.* The `χ_ℓ²`-isotypic part of `⋀⁴V_ℓ(E_i² × E_ρ²)` has rank 18, 14, 14, 12, 11 over `ℚ(ζ₁₂)`,
    `ℚ(i)`, `ℚ(ρ)`, `ℚ(√3)`, `ℚ`. The `χ_ℓ`-isotypic part of `⋀²` has rank 8, 7, 7, 6, 6. There is no hypothesis.
    - One arithmetic Frobenius at 13 (at 37 when `ℓ = 13`) is brought to `Gal(ℚ̄/ℚ)` through `iota : ℚ̄ → ℚ̄_p`.
      It satisfies `φ² − a_pφ + p = 0` on both Tate modules (TauCeti's relation, pulled back) with `(a, a′) =
      (6, 5)` at 13.
    - It has eigenvalue `p²` only on the balanced monomials of a CM eigenbasis. So the isotypic part is the span of
      the balanced monomials, the classes of 1.182.
    - These ranks are the pole orders of 1.169's `L(H⁴, s)` at `s = 3`.
  - *Inertia at 2 and 3.*
    - (i) `χ_ℓ = 1` on inertia at `p ≠ ℓ`.
    - (ii) Néron–Ogg–Shafarevich at the good primes (`E_ρ` at 2, `E_i` at 3), pulled back along `iota`.
    - (iii) Inertia moves `i` at 2 and `ρ` at 3, by the Artin symbol, Lubin–Tate `χ_p` and a stabilizer argument.

    Given (iv), `dim (⋀⁴V)^{I_p} = 20` for the actual inertia groups.
  - *The bad Euler factor.* Given (iv), any arithmetic Frobenius lift at `p = 2, 3` preserves `(⋀⁴V)^{I_p}`. On it
    `φ² = p⁴` and the trace is `8p²` (a signed count checked by kernel `decide`). So the `p²`-eigenspace has
    dimension `(20 + 8)/2 = 14`, the `−p²`-eigenspace has dimension 6, and together they fill the invariants. The
    local factor is `(1 − p²X)¹⁴(1 + p²X)⁶`, whether or not `φ` fixes `i` (at 2) or `ρ` (at 3).
  - *Graphs and the Weil pairing.* `θ(φ) = B(x, y)⁻¹(ι(j₁y)ι(j₂φx) − ι(j₁x)ι(j₂φy))` is independent of the
    pair `(x, y)` and satisfies `⋀²g θ(φ) = χ·θ(ψ)` when `g` multiplies `B` by `χ`. With `B` TauCeti's Weil
    pairing read in `ℤ_ℓ(1)` (alternating, `e(σx, σy) = χ_ℓ(σ)e(x, y)`, nonzero on every basis), it sends `[i]`
    and `2[ρ] + 1` to multiples of `D₄` and `D₃`. So 1.182's `End`-valued cycle classes are the `⋀²` classes,
    Galois-equivariantly up to `χ_ℓ`.
- **Not in Lean.**
  - Local property (iv).
  - That the balanced monomials are spanned by cycle classes, products of the divisors of 1.182 and S43; with
    this the count would become the Tate conjecture for `H⁴` of this fourfold.
  - The Rankin–Selberg object `L(f₁₆ ⊗ f₂₇)`.
- **Update, 8 Dec 2026 (lane C round 11, `HodgeRho/EulerTwoThree.lean`).** The split is now stated as the Euler
  factor: given (iv), `euler_two` gives `det(1 − Xφ | (⋀⁴V)^{I₂}) = (1 − 4X)¹⁴(1 + 4X)⁶` in every basis (Mathlib's
  `Matrix.charpolyRev`), with characteristic polynomial `(X − 4)¹⁴(X + 4)⁶`; `euler_three` gives the same at 3
  with 9. The abstract step is `charpoly_of_split` (two eigenspaces for `±a`, `a ≠ −a`, filling the space) and its
  restriction form `charpoly_restrict`. Standard axioms, rechecked by the main session.
- **Classical link.**
  - Tate (1965) and Pohlmann (1968), Tate classes of CM abelian varieties `[memory]`. Tate's conjecture that the
    rank of the Tate classes is the order of the pole, here checked for `H⁴` and `H²` of `E_i² × E_ρ²`.
  - Silverman AEC V.2.3.1 for the Frobenius relation.
  - Néron–Ogg–Shafarevich; Serre and Tate (1968) for inertia invariants and the bad factor.
  - Weil (1948) and Tate (1966) §1 for `End(E)` as the cross part of `NS(E × E)`.

  Our links reaching classical results:
  - one split Frobenius with a polynomial-division certificate (`Frob4`), for the count;
  - `glob`/`iota`, joining TauCeti's local Galois groups to `Gal(ℚ̄/ℚ)`, which neither library does (listed
    8 Dec 2026 at TauCeti pin 0ebf08e: `inertiaSubgroup`, `IsArithFrobeniusLift`, `TateModule/*`, local
    `artinMap`; Mathlib `Ideal.inertia` for finite Galois only);
  - the S54 Gauss-sum traces;
  - the `A² = a²` eigenspace formula, for the split.

  No novelty is claimed.
- **Open.**
  - (iv), by one of three routes:
    - (A) potential good reduction with Kraus's conditions at 2 and 3, to exclude good reduction over any
      extension with `e ≤ 4`;
    - (B) the main theorem of complex multiplication, shared with S79's H2;
    - (C) explicit torsion with Serre–Tate `ℓ`-independence.
  - Algebraicity of the balanced monomials.
  - Rankin–Selberg.
- **Could parallel.** Fibre: one Frobenius suffices. A single element with generic eigenvalues cuts the isotypic
  part down to the balanced monomials, as one Hecke operator with distinct eigenvalues splits a space of modular
  forms. At the bad primes the split `14 + 6` is read off from `trace = 8p²` alone, the same
  trace/dimension formula as for an involution.

### 1.189 Faltings heights across the isogeny class of 11: `h(11a3) = h(11a1) − ½ log 5`, `h(11a2) = h(11a1) + ½ log 5`, from Vélu over `ℂ`; Atkin–Swinnerton-Dyer at every prime of level 11; `ρ̄₃(11a1)` irreducible (8 Dec 2026)

- **Status.** Lean, standard axioms (77 theorems rechecked by the main session, with `birchSwinnertonDyer_11a1`
  after the duplicate removal). No named inputs.
  - Files: `TauTrack/Szpiro/{FaltingsIsogeny11, ShaThree11}.lean` (new), `AtkinSwinnertonDyer11.lean` (extended),
    `ShaFive11.lean` (the duplicate `card_point_curve11a3` removed in favour of S52's).
  - Construction sheet `docs/CS-SHA3-11.md`, with `scripts/numerics/sha3_11{,b,c}.py` (PARI, calibration only).
  - Main names: `sumInvPow_four`, `sumInvPow_six`, `exists_overlattice`, `five_mul_mem_of_chords`,
    **`covolume_periodLattice_E3Q`**, **`covolume_periodLattice_E11Q`**, **`faltingsHeight_E3Q`**,
    **`faltingsHeight_E2Q`**, `faltingsHeight_E3Q_eq`, `faltingsHeight_E2Q_eq`, `algorithmicSzpiroRatio_E3Q`,
    `algorithmicSzpiroRatio_E2Q`, **`szpiro_faltings_class11`**; **`newform11_mul_modEq_of_prime`**,
    `newform11_eleven_mul_eq`, `LFunction_E11Q_mul_modEq_of_prime`; `eval_Ψ₃_E11Q`, `psi3_ne_zero`,
    **`xCoord_notMem_range_of_three_nsmul_eq_zero`**, `torsionBy_three_E11Q`.
- **Statement.**
  - *Lattices and heights.* Let `Λ` be a lattice and `u ∉ Λ` with `5u ∈ Λ`. Then `Λ′ = Λ + ℤu` has
    `covol Λ = 5·covol Λ′`, `g₂(Λ′) = 120(a² + b²) − 19g₂` and `g₃(Λ′) = 280(a³ + b³) − 42g₂(a + b) − 55g₃`, where
    `a = ℘(u)` and `b = ℘(2u)`. These are Vélu's formulas over `ℂ`, from `Σ(l − x)⁻⁴` and `Σ(l − x)⁻⁶` in terms of
    `℘` and the differential equation.
    - With `℘(u) = −1/3` (the point `(0, 0)` on 11a3) and `℘(u) = 14/3` (the point `(5, 5)` on 11a1), TauCeti's
      lattice recovery identifies `Λ′`. So `covol Λ(11a3) = 5·covol Λ(11a1) = 25·covol Λ(11a2)`.
    - Hence `h(11a3) = −½ log(20π²⟨f, f⟩)`, `h(11a1) = −½ log(4π²⟨f, f⟩)` (1.173) and
      `h(11a2) = −½ log(⅘π²⟨f, f⟩)`, with Szpiro ratios 1, 5, 1.
  - *Congruences.* `a(pm) ≡ a(p)a(m) (mod p)` for every prime `p`, by the Hecke recursion. This includes `2, 3, 5`,
    where round 9's Cartier route stopped because Fricke's normalisation inverts `12000 = 2⁵·3·5³`. At 11 the law
    is exact: `a(11m) = a(m)`.
  - *Mod 3.* `ψ₃ = 3x⁴ − 4x³ − 60x² − 237x − 21` has no rational root. Over every field containing `ℚ`, a nonzero
    3-torsion point has an irrational abscissa. So `ρ̄₃` is irreducible, 11a1 has no rational 3-isogeny, and
    `E(ℚ)[3] = 0`.
- **Not in Lean.**
  - The mod-3 image is all of `GL₂(𝔽₃)` (PARI: `ψ₃` has Galois group `S₄`). This is in the sheet only.
  - `E(ℚ₃)[3] = 0` and `E(ℚ₁₁)[3] = 0`. The tools are TauCeti's `TorsionReduction`, which needs `𝒪[ℚ_v]`
    plumbing.
  - `Ш(11a1)[3]` itself. The sheet compares a full 3-descent (octic `K = ℚ(P)`, `h = 1`, unit rank 4),
    restriction to the quartic `ℚ(x(P))` (not cheaper: `E` has analytic rank 1 there) and S56's strict/relaxed
    bound, and keeps Kolyvagin at `p = 3` (S79) as the main route.
- **Classical link.**
  - Raynaud, *Hauteurs et isogénies* (1985) `[memory]`: an étale `ℤ/5` kernel raises the Faltings height by
    `½ log 5`, and a `μ₅` kernel lowers it. Faltings' bound `|h(E) − h(E′)| ≤ ½ log deg` is attained at both
    steps.
  - Vélu (1971); the Atkin–Swinnerton-Dyer congruences; Serre (1972) on irreducibility for semistable curves.

  Our links reaching classical results: Mathlib's power series of `℘` and TauCeti's lattice recovery, rather than
  a model of the isogeny over `ℤ`; 1.173's `faltingsHeight_E11Q_eq`; the LevelEleven Hecke recursion. No novelty is
  claimed.
- **Open.** The two local statements at 3 and 11; `GL₂(𝔽₃)` in Lean; `Ш(11a1)[3]` and `Ш[p]` for `p ≥ 7` through
  S79's Kolyvagin route (lane E's next stage).
- **Could parallel.** Fibre: the class of 11 is a ladder of three lattices, each of index 5 in the next. The
  Faltings height climbs in steps of `½ log 5`, while the Szpiro ratio is 5 only in the middle. The covolume tracks
  the kernel; the discriminant tracks the Tamagawa number, `c₁₁ = 1, 5, 1` along the same ladder.

### 1.190 Honda's route made generic: a second, bound-free Eichler–Shimura for 11a1; 389a1 parametrized by theta series of its maximal order, with modularity and the rank clause from one finite check; BSD for 37a1 reduced to `L′(f, 1) = Ω·R·#Ш` (8 Dec 2026)

- **Status.** Lean, standard axioms (136 theorems rechecked by the main session).
  - Files: `TauTrack/BSDLadder/{HondaParametrization, EichlerShimura11Honda, BSD37LeadingCoeff,
    Traces389Feasibility, X0ThreeEightyNineShells, X0ThreeEightyNineCurve, Traces389Honda}.lean`.
  - Main names: **`frobeniusTrace_eq_of_param_int`**, **`frobeniusTrace_curve11a2_eq_newform11'`**, `Rel389`,
    `Coeffs389`, `coeffs389_le_20`, `sturm20`, `rel389_of_coeffs`, **`traces389_of_rel389`**,
    `traces389_of_coeffs`, `coeff_eq_LFunction_of_coeffs`, **`analyticOrderNatAt_eq_finrank_389a1_of_coeffs`**,
    `tamagawaNumberAt_curve37a1_primeThirtySeven`, `tamagawaProduct_E37Q`, `card_torsion_E37Q`, `regulator_E37Q_eq`,
    `exists_index_E37Q`, `bsdQuotient_E37Q_eq_two_mul`, **`birchSwinnertonDyer_E37Q_iff`**.
  - One named input, `Coeffs389`: the weight-20 identity `4h² = φ²·F·I` in `ℤ⟦q⟧` for the coefficients
    `q⁰, …, q⁶⁵⁰`. It is finite and true (checked to `q⁷¹⁹` by script), and it is a statement about representation
    numbers of 14 quaternary forms, not about the curve. The witness `coeffs389_le_20` checks `q⁰, …, q²⁰` in the
    kernel. Only the 389 results depend on it.
- **Statement.**
  - *The generic theorem.* Let `E` have `a₁ = 0`, `a₃ = 1`. Suppose there are `A`, `B`, `h` over `ℤ_p` with
    `A(0) = 1`, `B(0) = −2`, `θA − 2A = hB`, `B² = 4A³ + b₂A²q² + 2b₄Aq⁴ + b₆q⁶`, and Hecke relations for `h`.
    Then `a_p(E mod p)` is the `p`-th Hecke eigenvalue. No coefficient bound is used.
  - *11a1 again.* Lane E's Fricke functions (`relZ`) satisfy the hypotheses, which gives a second proof of
    `a_p(11a1) = a(p)` with no Hecke `O(n)` bound and no Cartier step.
  - *389a1.* Write `F` and `G` (weight 4) as integral combinations of products of the theta series of 14 of the 22
    quaternary lattices at level 389, those on which the newform's Brandt eigenvector `v` is nonzero (the
    maximal orders of the algebra ramified at 389 have 33 left ideal classes). Put `x = G/F` and `2y + 1 = H/(F²f)`, where
    `H = F·ϑG − G·ϑF` has weight 10. The curve becomes the weight-20 identity `H² = f²F(4G³ + 4G²F − 8GF² + F³)`.
    - Sturm (index 390, 650 coefficients) reduces it to `Coeffs389`.
    - From the identity Honda's route gives `Traces389`, hence modularity of 389a1 and BSD's rank clause in rank 2
      (1.161's analytic rank 2 with the Mordell–Weil rank 2).
  - *37a1.* Tate's algorithm gives type `I₁`, `c₃₇ = 1`. The torsion is trivial, `R = ĥ(generator)`,
    `ĥ((0, 0)) = n²R`, and the BSD quotient is `2ω·ĥ(gen)·#Ш`. So TauCeti's BSD for 37a1 is equivalent to
    `L′(f, 1) = Ω·R·#Ш`, given finite `Ш`.
- **Not in Lean.**
  - `Coeffs389` beyond `q²⁰`. This needs a histogram shell counter with a soundness proof and blocked
    convolutions; a W-symmetric Sturm lemma would halve it.
  - For 37a1: `n = 1` (needs an explicit bound on `|ĥ − h|`), the value of `ĥ((0, 0))` (no library has local
    heights; listed 8 Dec 2026), the Gross–Zagier identity, and `#Ш = 1`.
- **Classical link.**
  - Honda (1968, 1970) `[memory]`, formal groups of curves with a modular logarithm.
  - Eichler (1954), Shimura (1958).
  - Eichler (1955), Pizer (1980): theta series of maximal orders.
  - Buhler–Gross–Zagier (1985) and Zagier (1985) `[memory]`: 389a1.
  - Tate's algorithm; Sturm (1987).

  Our links reaching classical results: the generic Honda theorem of 1.184 (`FormalES`), now parametrization-driven;
  lane E's Fricke set-up; the theta-series parametrization technique of `X0ThirtySevenCurve`, carried from four
  lattices at 37 to fourteen of the 22 at 389; TauCeti's Tate algorithm, regulator and `eq_of_sturm_bound`. No novelty is
  claimed.
- **Open.** `Coeffs389` in the kernel. The four 37a1 pieces now belong to S79 (`docs/S79-HEEGNER-PLAN.md`, G and K).
- **Update (14 Dec 2026).** No input remains: `coeffs389` (to `q⁶⁵⁰`), `traces389`, `coeff_eq_LFunction_389a1` and `analyticOrderNatAt_eq_two_389a1` are theorems (`BSDLadder/Coeffs389/Proof.lean`; entry 1.255).
- **Literature, 8 Dec 2026** (`docs/LITERATURE-MODULARITY-ROUTES.md`). Route 1 is a known variant: Honda (1968)
  Theorem 3 is the last step, and Nart (1993) §3 proves `L(E, s) = L(f, s)` from a formal-group map out of
  `J₀(N)^new` by the same functional-equation lemma; the corpus uses an explicit curve parametrized in `q` instead.
  A parametrization of 389a1 (or of any curve) whose coordinates are written in quaternary theta series was not
  found.
- **Could parallel.** Fibre: one identity of modular forms per curve. At 11, 37 and 389 the curve is a relation
  among theta series or Fricke functions, checked by Sturm. Honda's theorem turns that single identity into every
  `a_p` at once: modularity becomes a finite computation on lattices.

### 1.191 The `p`-torsion of a good-reduction curve over `ℚ_p`, both shapes: ordinary `0 → ω ⊗ unr(ā_p⁻¹) → E[p] → unr(ā_p) → 0` with `#Ê[p] = p`; supersingular `Frob² = −ω`, trace 0, determinant `ω`; the `T^p` coefficient of `[p]` is `a_p` (8 Dec 2026)

- **Status.** Lean, standard axioms (74 public theorems rechecked by the main session). No named inputs: the Frobenius
  lift has TauCeti's `exists_isArithFrobeniusLift`, `σ²` and inertia satisfy the `μ_{p²−1}` hypothesis, and `n` only
  picks a representative.
  - Files: `TauTrack/FontaineLaffaille/{HasseBridge, OrdinaryReduction, SupersingularFrob}.lean`, on 1.185.
  - Main names: `nsmul_tautologicalPoint`, `nsmulSeries_eq_expand`, **`coeff_p_nsmulSeries`**, `coeff_pSeries_zmod`,
    `ordUnit_eq`, `coeff_invariantDifferential_eq_frobeniusTrace`, `coeff_sq_nsmulSeries`,
    **`ssUnit_eq_neg_one`**, `ssUnit_curveX3SubX`, `ordConn_arithFrob_trace`; `exists_root_near`,
    `norm_inertia_sub_lt_one`, `norm_frob_sub_pow_lt_one`, `redFp`, `ker_redTors`, `range_redTors`,
    **`nat_card_ordConn`**, **`exists_ord_comparison_bijective`**, **`nat_card_etale`**, `inertia_sub_mem_ordConn`,
    `arithFrob_sub_mem_ordConn`, `frobRed_eq_trace_smul`, **`det_arithFrob`**; `ss_cris_gal_quad`,
    `frob_eta_pow_succ`, `ss_cris_frob_sq`, `ss_cris_frob_not_scalar`, **`frob_sq_torsion`**,
    **`frob_not_scalar_torsion`**, `gal_quad_comm_torsion`, `frob_sq_torsion_curveX3SubX`,
    `residue_galInteger_of_isArithFrobeniusLift`, `hom_rankOne_wild_arithFrob`, `omegaRed`.
- **Statement.** Let `E/ℤ` have good reduction at an odd prime `p`, and let `σ` be any arithmetic Frobenius lift.
  - *The Hasse bridge.* On formal points `[p] = V∘F`, built from lane D's `π² = a_pπ − p` (1.184). So
    `[p](T) = V(T^p)`, and the `T^p` coefficient of `[p]` is `a_p` mod `p`. That is `ā = ā_p` (`ordUnit = ā_p⁻¹`),
    and the coefficient of `T^{p−1}` in the invariant differential is `a_p`, a second route to lane E's
    Cartier–Hasse (1.177). In the supersingular case the `T^{p²}` coefficient is `−1`, so `ū = −1` for every
    supersingular `E`, in particular `E_i` at `p ≡ 3 (mod 4)`.
  - *Ordinary.* Reduction maps `E[p]` onto `Ẽ[p](𝔽̄_p)` with kernel `Ê[p]`. Since `#E[p] = p²` and each side has
    at most `p` elements, `#Ê[p] = p` and the comparison `Ê[p] ≅ T*(M₁(−ā⁻¹))` is a Galois-equivariant bijection. On
    `Ê[p]` inertia acts by `ω` and `σ` by `ζ̄(σ)ā_p⁻¹`. On the étale quotient, of order `p`, inertia is trivial and
    `σ` acts by `a_p` (from `Fr = a_p` on `Ẽ[p]`). The two characters multiply to `ω`.
  - *Supersingular.* `σ²` acts on `E[p]` as the scalar `−ω(σ)` and `σ` is not a scalar, so its characteristic
    polynomial is `X² + ω(σ)`: trace `0 = ā_p`, determinant `ω`. `G_{ℚ_{p²}}` acts through an abelian quotient, on
    `T*(M(u))` by a character of order dividing `p² − 1` that is `ω₂` on inertia.
- **Not in Lean.**
  - The characteristic polynomial as `LinearMap.charpoly`, because `E[p]` carries no `ZMod p`-module structure here.
  - The `𝔽_{p²}`-line structure on `E[p]` itself, and the semilinearity `σ[αξ] = [αηξ^p]` as a theorem.
  - The Serre–Tate extension class.
  - A Fontaine–Laffaille comparison morphism for the étale quotient.
  - The Weil-pairing argument for `ū = −1`.
- **Classical link.**
  - Serre (1972) Prop. 12 and §1.11, the two shapes of `ρ̄_{E,p}|_{G_{ℚ_p}}`.
  - Silverman AEC V.2.3.1, IV.7, VII.2.1–VII.3.1.
  - Katz (1973) `[memory]`: the Hasse invariant as the `T^p` coefficient of `[p]`.

  Our links reaching classical results:
  - lane D's formal Frobenius (1.184), for `[p] = V∘F`;
  - TauCeti's `reductionHom` over `ℚ̄_p` with a counting argument, for `#Ê[p] = p`;
  - our Fontaine–Laffaille objects (1.179, 1.185), for the shapes.

  The searches of 8 Dec 2026 recorded no existing link between `[p]` and the trace: octo (scope everything, five
  queries), TauCeti grep, and the corpus and morley-smith-formal at `origin/main`. No novelty is claimed.
- **Open.** As in "Not in Lean". Next is the global use of these shapes: the irreducibility criterion for
  semistable curves that S79's K2 needs (`docs/S79-HEEGNER-PLAN.md`).
- **Could parallel.** Fibre: `a_p` read three ways at once. It is the `T^p` coefficient of `[p]`, the `T^{p−1}`
  coefficient of the invariant differential, and the Frobenius on the étale quotient. Ordinary and supersingular
  are the two cases `a_p ≢ 0` and `a_p ≡ 0`, the same dichotomy as split and inert primes in the CM field.

### 1.192 Weak–strong uniqueness for Navier–Stokes on `𝕋³` in Fourier variables: a Leray–Hopf solution with the data's energy equals any strong solution on `[0, T]` whose gradient lies in the Wiener algebra; the relative energy and the identity `b(u,u,v) + b(v,v,u) − b(v,v,v) = −b(w,v,w)` (8 Dec 2026)

- **Status.** Proved in Lean, with standard axioms (`S73/WeakStrongTools.lean`,
  `S73/WeakStrong.lean`, commit `2b73ee0`; S73-PLAN §20).
- **Statements.** Modes `û_k(t) ∈ ℂ³` on `ℤ³`, `w = U − v`.
  - *Strong class* `IsStrong ν T M u₀ v`: on `[0, T]` the field is real, divergence-free and
    mean-zero, each mode is continuous, the nonlinearity is integrable, the weak form holds, and
    `∑_k |k|·‖v̂_k(t)‖ ≤ M` (gradient in the Wiener algebra, so `‖∇v‖_∞ ≤ M`).
  - *Product rule* for primitives (`mul_of_integral`, `pair_of_integral`): if
    `F = F(0) + ∫f` and `G = G(0) + ∫g` then `FG = FG(0) + ∫(fG + Fg)`, through Mathlib's
    absolutely continuous FTC.
  - *Trilinear form* `b(x, y, z) = ∑_{k,p} i(x̂_p · (k − p))(ŷ_{k−p} · z̄̂_k)` (`tri`):
    `b(x, z, y) = −b(x, y, z)` for divergence-free `x` and real `y, z` (`tri_swap`), by the
    involution `(k, p) ↦ (p − k, p)` termwise; so `b(x, y, y) = 0` (`tri_self`). Bounds
    `∑|terms| ≤ 3M(E_x + E_z)/2` with the Wiener weight on either of the last two slots
    (`sum_norm_tt_le_mid`, `sum_norm_tt_le_last`), by the shear `(k, p) ↦ (k − p, p)` and
    discrete Young.
  - *Per-mode relative energy* (`nsq_sub_eq`) and, summing over finite `K` and passing to the
    limit by dominated convergence, the relative energy inequality (`relative_energy`):
    `∑_K|ŵ_k(t)|² + 2ν∫₀ᵗ∑_K|k|²|ŵ_k|² ≤ 2∫₀ᵗ rel`, where `rel` collects the three cross terms.
  - *The cancellation* (`tri_decomp`): `b(u,u,v) + b(v,v,u) − b(v,v,v) = −b(w,v,w)`, so
    `rel ≤ 3M‖w‖²` (`rel_le`), and Grönwall gives `w = 0` (`weak_strong`).
  - *Witness.* The decaying shear, `v̂_{e₂}(t) = e^{−νt}(a, 0, 0)` with the conjugate at `−e₂`,
    is strong (`shear_isStrong`): for each `p`, either `û_p · (k − p) = 0` or `û_{k−p} = 0`, so the
    nonlinearity vanishes. Every Leray–Hopf solution from shear data is the decaying shear
    (`lerayHopf_shear`), and so is every Galerkin limit (`galerkin_shear`), through
    `exists_lerayHopf` (1.153, S73-PLAN §18.2).
- **Named inputs.** `IsStrong` (witness `shear_isStrong`), `IsLerayHopf` with
  `E₀ = ∑|û₀|²` (witness `exists_lerayHopf`, used in `galerkin_shear`). Neither contains the
  conclusion: `IsStrong` says nothing about `U`, and `IsLerayHopf` nothing about `v`.
- **Not in Lean.** Serrin's full class `v ∈ L^r(0,T; L^s)`, `2/r + 3/s = 1` (we use the
  Wiener class with a constant bound); a time-dependent bound `M(t) ∈ L¹`, which the same proof
  takes once Grönwall is used with a variable coefficient.
- **Classical link.**
  - Leray (1934): uniqueness among turbulent solutions while a regular one exists.
  - Prodi (1959), Serrin (1963): weak–strong uniqueness under integrability of the strong
    solution.
  - Constantin–Foias (1988), *Navier–Stokes Equations*, ch. 10: the energy method used here.
  - Mathlib's absolutely continuous FTC; TauCeti's integral Grönwall
    (`le_mul_exp_of_le_add_mul_integral`).

  The links of ours that reached these results: `tri_self` is the `ℤ³` form of
  `GalerkinEnergy.pair_nonlin_eq_zero` (energy conservation of the truncated system), and the
  triad bounds extend `norm_trm_le` and `sum_mul_norm_le` from the Galerkin existence proof.
  The energy inequality of `IsLerayHopf` (1.153) is the only input on `U`.
- **Could parallel.** Fibre: the energy once more, now relative to a second solution. The
  cancellation `b(w, w, w) = 0` that conserves energy is the same one that kills the cubic term
  in `rel`; only the cross term `b(w, v, w)`, controlled by `∇v`, survives. The witness is the
  first exact non-trivial solution in the corpus: a shear has no triads, so the lattice sees it
  as a free (linear) flow.

### 1.193 The free energy of Kraichnan's equilibria as lattice-point moments: `2 log(Z(α,β)/Z(α,0)) = ∑_j (β²/α²)ʲ/j · ∑_{n≤N} r₃(n)nʲ`; the helicity cumulants of the energy-only equilibrium are `κ_{2j}(H) = (2j−1)! α^{−2j} M_j`; the moments are partial sums of the Epstein zeta of `ℤ³` at its trivial zeros (8 Dec 2026)

- **Status.** Proved in Lean, with standard axioms (`S73/FreeEnergy.lean`, commit `2a119eb`;
  S73-PLAN §21). No named inputs.
- **Statements.** On a symmetric `S ∌ 0`, with `M_j(S) = ∑_{k ∈ S}|k|^{2j}` (`mom`):
  - *Free energy* (`hasSum_freeEnergy`): for `α > |β||k|` on `S`,
    `2 log(Z(α, β)/Z(α, 0)) = ∑_{j ≥ 1} (β²/α²)ʲ/j · M_j(S)`, from
    `−∑_k log(1 − β²|k|²/α²)` (`two_mul_log_Z_ratio`). On `S_N` the coefficients are
    `∑_{n=1}^N r₃(n)nʲ` (`mom_ball`, `hasSum_freeEnergy_ball`).
  - *Cumulants.* Let `P_α = e^{−αE}dμ/Z(α, 0)` (`gibbsP`, a probability measure). Then
    `E[e^{tH}] = Z(α, −t)/Z(α, 0)` (`mgf_hel`), so Mathlib's `cgf` of the helicity is half the free
    energy (`hasSum_cgf_hel`). Its Taylor series at `0` is the cumulant series
    (`hasFPowerSeriesAt_cgf_hel`). Hence the odd cumulants vanish (`cumulant_hel_odd`),
    `κ_{2j}(H) = (2j − 1)! α^{−2j} M_j(S)` (`cumulant_hel_even`, `cumulant_hel_ball`), and
    `E[H²] = M₁(S)/α² = α^{−2}∑_{n ≤ N} n r₃(n)` (`integral_hel_sq`, `integral_hel_sq_ball`, through
    Mathlib's `iteratedDeriv_two_cgf_eq_integral`).
  - *Flat spectrum.* At `β = 0` every mode has mean energy `1/α`, so the Sobolev moment
    `‖u‖²_{Ḣʲ} = ∑|k|^{2j}|û_k|²` has mean `M_j(S)/α` (`integral_sob`), and
    `2 log(Z(α,β)/Z(α,0)) = ∑_j (β²/α²)ʲ/j · α⟨‖u‖²_{Ḣʲ}⟩_{α,0}` (`hasSum_freeEnergy_sob`).
  - *Heat flow from the equilibrium.* The `σ`-moment at time `τ` of the Stokes flow from the `β = 0`
    field has mean `α⁻¹∑_{k ∈ S}|k|^{2σ}e^{−2ν|k|²τ}` (`integral_stokesMom`). On `S_N` this
    truncated heat moment converges to `LatticeEpstein.heatMoment ν σ τ` as `N → ∞`
    (`tendsto_heatBall`). The limit's Mellin transform in `τ` is `Γ(w)(2ν)^{−w}Z(w − σ)`
    (`mellin_heatMoment`, 1.110).
  - *Trivial zeros.* `M_j(S_N)` is the `N`-th partial sum of `∑ r₃(n)n^{−s}` at `s = −j`
    (`mom_ball_eq_term`). The continuation `Z3` vanishes at `s = −j` for `j ≥ 1` (`Z3_neg_nat`).
    With `Z3(0) = −1` (`LatticeDyadic.Z3_zero`), the regularised values are `#S_∞ = −1` and
    `M_j(S_∞) = 0`.
  - *Shell spectrum.* `r₃(n)α/(α² − β²n) = ∑_j β^{2j}/α^{2j+1} · nʲr₃(n)` (`hasSum_shell_mean`).
    So the Gibbs mean of the shell energy is the `n`-th coefficient of
    `∑_j β^{2j}/α^{2j+1} Dʲ(θ³ − 1)`, with `D = q d/dq` (`hasSum_shell_spectrum`).
- **Classical link.**
  - Kraichnan (1973): absolute equilibria. The cumulant expansion of a Gaussian free energy is
    standard statistical mechanics; for log-determinants it is the trace-log expansion
    `log det(1 − A) = −∑ tr Aʲ/j`.
  - Epstein (1903): the trivial zeros of `Z_{ℤ³}` come from the poles of `Γ(s)` in
    `Λ = π^{−s}Γ(s)Z`.
  - Ray–Singer (1971), Hawking (1977): ζ-regularised determinants, `log det = −Z′(0)`. Here the
    regularised moments `Z(−j)` vanish, so the formal expansion of the infinite-volume free energy
    is zero term by term.

  Our links reaching these results:
  - `Kraichnan.Z_sq_mul_prod` (1.171) gives the free energy as a sum of logarithms.
  - `prod_ball_eq` / `mom_ball` give the shells.
  - `LatticeDyadic.Z3` (1.112) is the entire-in-`s ≠ 3/2` form of the Epstein zeta function that
    makes the trivial zeros a two-line proof.
  - The same `Γ`-pole mechanism gives the trivial zeros of `ζ` and `L(χ₄)` in
    `S42/GaussNonvanishing` and the complex-place term of 1.81.

  Corpus search, 8 Dec 2026: `git grep` at `origin/main` of formal-workshop and
  morley-smith-formal for `cgf`, `cumulant` and `Gamma_neg_nat_eq_zero`. It found trivial zeros for
  `ζ`, `L(χ₄)` and Eisenstein moments only; there was no cumulant work and no Epstein `ℤ³` zeros.
- **Could parallel.**
  - Fibre: the same multiplicities `r₃(n)` again. Every Gaussian quantity factorises over shells,
    so the helicity cumulants, the free energy and the heat moments are three generating functions
    of one sequence `nʲr₃(n)`: the coefficients of `Dʲθ³`.
  - The vanishing of `Z(−j)` says the cumulants have no "bulk" regularised value. What survives
    as `N → ∞` is the Weyl growth `M_j(S_N) ~ (4π/(2j + 3))N^{j+3/2}`: by Perron's formula, the
    residue of `Z(s − j)Nˢ/s` at `s = j + 3/2`, where `Res_{3/2} Z = 2π`. This is not stated in
    Lean.

### 1.194 The four curves give everything on `E_i² × E_ρ²`: every ℓ-adic Tate class of `H²` and `H⁴`, over each of the five fields, is spanned by classes of `E × 0`, `0 × E`, `Δ` and the CM graph on each factor and their products (8 Dec 2026)

- **Status.** Lean, standard axioms (93 declarations rechecked by the main session).
  - File: `TauTrack/HodgeRho/FourCurves.lean`.
  - Main names: `omega`, `omega_indep`, `clI`, `clR`, `clI_indep`, `clI_eq`, `clR_eq`,
    `fam4_linearIndependent`, `galV_uI`, `galV_wR`, `tate2_bases`, `tate4_bases`, `tate4_eq_mul`,
    **`four_curves_H2`**, **`four_curves_H4`**, **`four_curves`**.
  - No named input. The only hypotheses say that the coefficient field `k ⊇ ℚ_ℓ` contains `i` and `ρ`. The
    split Frobenius of 1.188 enters only through `isotypic4_eq` and `isotypic2_eq`, which have no hypothesis, so
    local property (iv) is not used.
- **Statement.**
  - *Cycle classes.* A divisor `x` in TauCeti's `NS(E × E) = ℤ[E × 0] ⊕ ℤ[0 × E] ⊕ End E` has S75's ℓ-adic
    realisation `(a, b, T)`. Its class is `clI x = a[pt₂] + b[pt₁] + θ_e(T)` in `⋀²V`:
    - `[ptⱼ] = e(x, y)⁻¹ xⱼ ∧ yⱼ` is the point class pulled back from copy `j`;
    - `θ_e` is 1.188's graph cross part, with `e` TauCeti's Weil pairing;
    - both are independent of the pair `x, y`, so `clI` is independent of the basis (`clI_indep`).

    An intersection `D · D′` has class `cl(D) cl(D′)` in the exterior algebra. In the CM eigenbases
    `u = ([pt₁], [pt₂], θ(1), θ[i])` and `w = ([pt₁], [pt₂], θ(1), θ([ρ] − [ρ̄]))`:
    `[E × 0] = u₁`, `[0 × E] = u₀`, `[Δ] = u₀ + u₁ + u₂`, `[Γ_i] = u₀ + u₁ + u₃`,
    `[Γ_ρ] = w₀ + w₁ + (w₃ − w₂)/2`.
  - *Galois descent.* Every basis class has character `χ_ℓ` except `u₃` (`χ_ℓχ₋₄`) and `w₃` (`χ_ℓχ₋₃`). This gives
    explicit bases of the Tate classes over `ℚ(ζ₁₂)`, `ℚ(i)`, `ℚ(ρ)`, `ℚ(√3)`, `ℚ`: sizes 8, 7, 7, 6, 6 for `H²`
    and 18, 14, 14, 12, 11 for `H⁴`. These are 1.188's ranks, now with named generators.
  - *The four curves.* For any bases `ei`, `er` (used only to normalise the classes):
    - the `χ_ℓ`-twisted `Gal(ℚ̄/F)`-invariants of `⋀²V` are the span of the classes of the curves among
      `E × 0`, `0 × E`, `Δ`, `Γ_[i]` (on `E_i²`) and `Γ_[ρ]` (on `E_ρ²`) that are defined over `F`;
    - the `χ_ℓ²`-twisted invariants of `⋀⁴V` are the products of two of them, for `F = ℚ(ζ₁₂)`, `ℚ(i)`, `ℚ(ρ)`,
      `ℚ`;
    - over `ℚ(√3)` one more class is needed, `[D₄] · [D₃]`. Neither factor is defined over `ℚ(√3)`, but their
      characters `χ₋₄`, `χ₋₃` multiply to the character of `ℚ(√3)`, so the codimension-two cycle is.
- **Not in Lean.**
  - The comparison of `clI`, `clR` with the étale cycle class map (SGA 4½, *Cycle*). With it, `four_curves` is
    the Tate conjecture for `H²` and `H⁴` of `E_i² × E_ρ²` over each field, in the form "spanned by cycle classes".
  - The Hodge side: that the same classes span `H^{2,2} ∩ H⁴(A, ℚ)` (S43's four-curves statement on each factor
    lifts the same way).
- **Classical link.**
  - Imai (1976): the Tate conjecture for products of elliptic curves over number fields, with the Tate classes
    generated by divisor classes. Kahn (2023) gives the history `[source: arXiv 2303.06690]`.
  - Weil (1948): `NS(E × E)` and `End E`. Tate (1965): the conjecture.

  Our links reaching it:
  - one split Frobenius at 13 (1.188), which cuts the isotypic part to the balanced monomials; this is close to
    Serre's Frobenius tori, used here as one explicit element with a polynomial-division certificate;
  - 1.188's Weil-pairing `θ`, which turns `End E` into `⋀²` classes Galois-equivariantly;
  - S43's four curves on `E_i × E_i` and Zeta12's `Γ_[ρ]`, the divisors themselves.

  Absence, 8 Dec 2026: `grep -rn` of TauCeti at pin 0ebf08e for `Tate conjecture`, `TateConjecture`,
  `Tate class` found only Tate cohomology in class field theory; `git grep` of morley-smith-formal at
  `origin/main` found only `TatePoles/PoleCount.lean` (the pole count, no cycles). No novelty is claimed.
- **Open.**
  - The étale cycle class comparison.
  - 1.188's (iv): proved in 1.201 by explicit twists; `det(1 − Xφ)` on `(⋀⁴V)^{I_p}` is done (1.188 with 1.201).
  - Rankin–Selberg `L(f₁₆ ⊗ f₂₇)`.
- **Could parallel.** Fibre: four curves per factor. The base case flagged for `E_i × E_i` (S43) now carries the
  whole fourfold, `H⁴` included, by products. The `ℚ(√3)` class is a product of two divisors, neither defined over
  `ℚ(√3)`, whose characters cancel. On Weil-type fourfolds (S44's `y² = x·h(x²)`) the exceptional Weil classes are
  not products of divisors at all; the twisted product here is the nearest shape among products.

### 1.195 The fourth coefficient of `Φ*(ΔE₆)` unconditionally: `∫₀¹ (Φ*f)₀(u + iv)e(−u) du = 2⁹·8!/π⁹·L(ΔE₆ ⊗ χ₋₄, 9)·e^{−2πv}`; Kohnen–Zagier at `D = −4` from holomorphy alone (8 Dec 2026)

- **Status.** Lean, standard axioms (110 declarations rechecked by the main session; `sixteenForm`,
  `sixteenForm_eq` use none, `discrim_sixteenForm` only `propext`).
  - Files: `TauTrack/ShimuraKohnen/{AdjointFourier, AdjointUnfold, AdjointRay, AdjointValue, PoincareFour}.lean`.
  - Main names: `adjFourier_eq`, `orbitDEquiv`, `integral_fdo_sixteen_eq`, `twistF_fricke`,
    `analyticOnNhd_rayF`, `rayF_eq_rayF_I`, `rayF_eq`, `gaussSum_chiNeg4`, `sum_chiM4_deltaE6`,
    **`adjFourier_deltaE6`**, `coeff_four_of_adjoint`, **`kohnenZagierMinusFour_of_holomorphic`**,
    `jacobi_unfold_constant`.
  - One named input remains, (H) of 1.187: a plus cusp form `G ∈ S⁺_{19/2}` whose two theta components are
    `adjMu 9 0 ΔE₆` and `adjMu 9 1 ΔE₆`. It is true classically (Kohnen 1985: the adjoint of the Shintani lift
    lands in the plus space) and does not contain the conclusion, which is a statement about `c_h(4)²/⟨h, h⟩`
    for the fixed generator `h`. The coefficient input (D) of 1.187 is now a theorem.
- **Statement.**
  - *(d1) The `u`-integral.* Fubini on `[0, 1] × 𝒟` with the majorant `kerCv`, then orthogonality of the
    characters: the first Fourier coefficient of `(Φ*f)₀` at height `v` is `√v` times a `𝒟`-integral of the
    kernel summed over forms of discriminant 16.
  - *(d2) Unfolding.* `PSL₂(ℤ) × Fin 4 ≃ {Q : Δ(Q) = 16}` from TauCeti's split-form classes; the summand is
    `SL₂(ℤ)`-invariant, so the `𝒟`-integral is an integral over `ℍ` (`integral_eq_tsum''`).
  - *(d3) The ray.* For `F = ΔE₆ ⊗ χ₋₄`, `Φ(w) = ∫₀^∞ y⁸w⁹F(yw) dy` is holomorphic on `ℍ` (q-expansion decay on
    `Γ₁(4)` and the Fricke law for `F`), constant on the imaginary axis, hence constant by the identity theorem,
    and equal to `i⁹·8!/(2π)⁹·L(F, 9)` by the Mellin transform on the axis. No termwise integration at the
    centre is needed.
  - *The value.* A shear `(t, y) ↦ (yt + a, y)`, Birch's twist identity `Σ_{c mod 4} χ₋₄(c)f(w − c/4) = −2i·F(w)`
    (with `g(χ₋₄) = 2i`), a Gaussian integral and `Φ ≡ Φ(i)` give `adjFourier_deltaE6` for every `v > 0`.
  - *Consequence.* Given (H), `c_G(4) = 2⁹·8!/π⁹·L(ΔE₆ ⊗ χ₋₄, 9)`, and with 1.187's adjointness this is
    Kohnen–Zagier at `D = −4`: `c_h(4)²/⟨h, h⟩ = 2¹⁷·8!/π⁹·L(ΔE₆ ⊗ χ₋₄, 9)/⟨ΔE₆, ΔE₆⟩`.
  - *Towards removing (H).* `PoincareFour.lean` is the construction sheet for a Jacobi Poincaré series
    `P^J ∈ J^cusp_{10,1}` at `(n, r) = (1, 0)`, sent to `S⁺_{19/2}` by the corpus's `toPlusCuspForm`. Proved so far:
    the unfolding constant `κ_J = Γ(17/2)/(2(4π)^{17/2})` (`jacobi_unfold_constant`).
- **Not in Lean.**
  - (H). Steps (p1)–(p7) of `PoincareFour`: convergence, holomorphy and modularity of `P^J`, its cusp condition,
    unfolding against `J^cusp_{10,1}`, the Jacobi–plus Petersson comparison, `⟨P₄, Φ*f⟩ = ⟨ΦP₄, f⟩`, and the
    unfolding of `P₄` against `Φ*f`. With `S⁺_{19/2} = ℂh` these remove (H).
- **Classical link.**
  - Kohnen and Zagier (1981) §II: the coefficient of `Φ*f` by unfolding against the discriminant-`D` forms
    `[memory]`. Shintani (1975), Kohnen (1985) for the adjoint `[memory]`.
  - Birch's lemma on twisting by a primitive character through Gauss sums; Hecke's Mellin transform.
  - Eichler and Zagier (1985) §5 for Jacobi Poincaré series `[memory]`.

  Our links reaching classical results: the corpus kernel majorant (`kerC` of 1.187) carried through Fubini;
  TauCeti's binary-quadratic-form classes for the orbit decomposition; S75's Fricke law for the decay of `F`
  at the cusp 0; the identity theorem on `ℍ` in place of contour shifting, which makes the ray integral
  independent of the direction without estimates in sectors. No novelty is claimed. Absence of Poincaré series,
  8 Dec 2026: octo (scope everything) found none; `grep -rli poincare` over Mathlib `NumberTheory` and TauCeti
  `NumberTheory` found only TauCeti's `normalizedPoincare` (GRH reduction); none in the corpus or in
  morley-smith-formal `origin/main`.
- **Open.**
  - (H), by (p1)–(p7).
  - The same for other `D < 0` and for `λ = 11` (1.183's isomorphism).
- **Could parallel.** Fibre: a holomorphic function constant on a ray is constant. The same move turns any
  Mellin transform along a ray into the central value without sector estimates, wherever the integrand is
  holomorphic in `w`: `L(f, k/2)` for other twists, and the periods of 1.180 and 1.189 read along rays other than
  the imaginary axis.

### 1.196 The Heegner point of discriminant `−7` on `X₀(11)` exactly: `τ_Q = (−9 + √−7)/22` goes to S48's `P_{−7} = (ω, 4ω − 4)`, by two automorphy factors and three Sturm identities, with no enclosure; `E(ℚ₃)[3] = E(ℚ₁₁)[3] = 0` for 11a1 (8 Dec 2026)

- **Status.** Lean, standard axioms (108 declarations; `Level11.dT` uses `propext` and `Classical.choice`
  only), rechecked by the main session. S79 stages 0 and H1 at level 11.
  - Files: `TauTrack/Kolyvagin/{LocalTorsion, LocalTorsion11}.lean`,
    `TauTrack/Heegner/{CMPoints, Level11Identities, Level11}.lean`; witness
    `scripts/numerics/heegner_level11_identities.py` (identities exact to `q³⁹`, the Gröbner basis over
    `ℚ(√−7)`, `X(τ_Q)` to 30 digits; rerun by the main session).
  - Main names: `eq_zero_of_nsmul_eq_zero_of_not_dvd`, `eq_zero_of_nsmul_eq_zero_of_coprime`,
    **`torsionBy_three_placeThree`**, **`torsionBy_three_placeEleven`**; `IsHeegner`, `IsHeegner.smul`,
    `smul_b_modEq`, `IsHeegner.dvd_b_sq_add`, `root_lower`, `root_fricke`; `sturm8`, `sturm12Delta`,
    `sturm12W`; `etaSq_tauQ`, `discriminant_tauQ`, `E₄_tauQ`, `heegner_algebra`, **`XY_root_formQ`**,
    **`weierstrassP_eich_tauQ`**.
  - No named inputs.
- **Statement.**
  - *Local torsion (generic in `p`).* With good reduction, an `n`-torsion point over `ℚ_p` is zero when the
    reduction has no `n`-torsion (the case `n = p` allowed when `q ∉ 𝔭^{q−1}` for `q ∣ n`); for any reduction,
    when `p ∤ n` and `gcd(n, c_p) = 1`. For 11a1: `E(ℚ₃)[3] = 0` (mod 3, `ψ₃ ≡ 2x³` forces `x = 0`, and
    `y² + y = 1` has no root in `𝔽₃`); `E(ℚ₁₁)[3] = 0` (`c₁₁ = 5`, and the only zero of `ψ₃` mod 11 is the node).
  - *Heegner forms (generic in `N`, for lane D).* `N ∣ a`; `Γ₀(N)` preserves them and `b mod 2N`;
    `b² ≡ −D (mod 4N)`; `[a/N, b, cN]` has root `Nτ`; the Fricke involution `[a, b, c] ↦ [Nc, −b, a/N]`.
  - *The point.* With `τ₀ = (1 + √−7)/2`: `τ_Q = γ₁τ₀` for `γ₁ = (−1 1; 2 −3)` and `11τ_Q = T⁻⁵τ₀`, with
    automorphy factor `ν = −2 + √−7` of norm 11.
    - The `η²` multiplier exponents at `γ₁` and `T⁻⁵` agree (7 mod 12, by `decide`), so `η(τ_Q)² = ν·η(11τ_Q)²`
      and `Δ(τ_Q) = ν⁶g(τ_Q)⁶`. Also `E₄(τ_Q) = ν⁴E₄(11τ_Q)`.
    - Three Sturm identities on `Γ₀(11)` (weights 8, 12, 12) write `E₂*/g`, `Δ/g⁶` and `E₄(11z)/g²` through
      Fricke's `X`, `Y`.
    - Elimination by an explicit certificate over `ℚ(√−7)`: the ideal of the curve and the two relations
      contains `2X − 1 + √−7` and `Y + 2 + 2√−7`. The `Δ` relation alone leaves five points; `E₄` picks one,
      and the sign from the `η²` multiplier is needed (`ν¹²` alone admits a second point).
  - In elliptic-logarithm form, for the period lattice of `modularParametrization11`:
    `℘(𝓔(τ_Q)) = ω − 1/3`, `℘′(𝓔(τ_Q)) = 8ω − 7`. So S48's `P_{−7}`, labelled `[script]` there as the image of
    `τ_{−7}`, is now that image by theorem.
- **Not in Lean.**
  - The other discriminants of S48 (`−8`, `−19`, `−43`), each with its own `ν`; the method is the same.
  - The `Pic(O)`-action on Heegner forms with fixed `b mod 2N` (S79 H2).
  - Classical facts in the docstrings: `E₂*/g = (10Y − 34X − 56)/(X − 16)`, which puts the cusp 0 at `(16, −61)`,
    and `w₁₁` acting on 11a1 as `P ↦ T − P` with `T = (16, −61)`.
- **Classical link.**
  - Heegner (1952), Birch (1975), Gross–Zagier (1986): Heegner points on `X₀(N)`; since `h(−7) = 1`, `y_K` is
    defined over `K = ℚ(√−7)`.
  - The usual computation is numerical (evaluate the parametrization at `τ_Q`, then recognise the algebraic
    point), or goes through the singular modulus `j(τ₀) = −3375` and the modular polynomial.

  Our links reaching it: the two transformation laws at the CM point (the `η²` multiplier and `E₄`) in place of
  the singular modulus; Fricke's coordinates and the parametrization of 1.177's lane (`X0ElevenParametrization`);
  the corpus's Sturm technique on `Γ₀(11)`. Absence, 8 Dec 2026: `grep -rli heegner` over TauCeti at pin
  0ebf08e finds class-number-one files only (`ClassNumberOne/SingularValue` covers `|D| = 3, 11, 19, 43, 67, 163`,
  not 7); Mathlib only `Chudnovsky.lean`; morley-smith-formal `origin/main` only S48's points. No novelty is
  claimed.
- **Open.**
  - S79 K1 (abstract Kolyvagin), K3 (the index through canonical heights), H2.
  - `P_{−8}`, `P_{−19}`, `P_{−43}` by the same method.
- **Could parallel.** Fibre: a CM point is fixed by a matrix of determinant `N` up to `SL₂(ℤ)`. Every modular form
  then satisfies an exact relation at `τ_Q`, and enough forms pin the point down without evaluating anything.
  The same two-law method should give Heegner points at 37 (lane D's H1), and singular moduli themselves as
  points of `X₀(1)`, by elimination instead of enclosure.

### 1.197 Gauss's three-squares formula on square classes: `G(n) = 12(H(4n) − 2H(n))` obeys Hurwitz's recursion at every odd prime and `G(4n) = G(n)`, as `r₃` does, so Gauss for squarefree `n` gives Gauss for every `n`; the class `n ≡ 7 (mod 8)` holds outright (8 Dec 2026)

- **Status.** Proved in Lean, with standard axioms (`S73/GaussSquareClass.lean`, commit `d52576d`;
  S73-PLAN §22). One named input, in `gauss_of_squarefree` and `gauss_of_squarefree_classical`:
  Gauss's formula on squarefree `n`, in Gauss's shape `r₃(n) = 12H(4n)` for `n ≡ 1, 2 (mod 4)` and
  `r₃(n) = 24H(n)` for `n ≡ 3 (mod 8)`. Witness: `gauss_squarefree_lt_32` (every `n < 32`, from
  `LatticeShells.r3_eq_hurwitz`). The input fixes `r₃` on squarefree `n` only; the theorem is the
  passage to every `n`.
- **Statements.**
  - *Cohen's factor* `c = (μχ) ⋆ σ₁` is multiplicative (`isMultiplicative_cohenAF`) and obeys
    `c(p^{a+2}) = (p + 1)c(p^{a+1}) − p c(pᵃ)` (`cohenAF_prime_pow_add_two`). Hence
    `c(p²m) = (p + 1)c(pm) − p c(m)` for every `m ≠ 0` (`cohenAF_sq_mul`) and
    `c(pf) = (p + 1 − χ(p))c(f)` for `p ∤ f` (`cohenAF_prime_mul`).
  - *Hurwitz's recursion for `H`* at every odd prime and every `N` (`hurwitz_rec_odd`):
    `H(p²N) = (p + 1 − (−N/p))H(N) − p H(N/p²)`, the last term only when `p² ∣ N`.
  - *The law at `2`* (`hurwitz_sixteen`): `H(16n) − 3H(4n) + 2H(n) = 0` for every `n`.
  - *`G` obeys the laws of `r₃`*: `G(0) = 1`, `G(4n) = G(n)` (`gaussRHS_four_mul`) and
    `G(p²n) = (p + 1 − (−n/p))G(n) − pG(n/p²)` (`gaussRHS_rec_odd`).
  - *The reduction* (`gauss_of_squarefree`): if `r₃(n) = G(n)` for squarefree `n`, then for every
    `n`.
  - *Gauss's classes.* `H(4N) = 2H(N)` for `N ≡ 7` and `H(4N) = 4H(N)` for `N ≡ 3 (mod 8)`
    (`hurwitz_four_mul_of_mod_eight_seven`, `hurwitz_four_mul_of_mod_eight_three`). So
    `r₃(n) = 0 = G(n)` for every `n ≡ 7 (mod 8)` (`gauss_of_mod_eight_seven`), and the input takes
    Gauss's shape (`gauss_of_squarefree_classical`).
- **Classical link.**
  - Gauss (1801, *Disquisitiones* art. 291–292): `r₃` through class numbers. Legendre (1798):
    `n ≡ 7 (mod 8)` is not a sum of three squares.
  - Hurwitz (1885): the class number `H` and its relations. The recursion for `r₃(p²n)` is
    `T(p²)θ³ = (p + 1)θ³` in weight `3/2`; Venkov (1929) and Pall (1940) by quaternions.
  - Dirichlet and Dedekind: the class number of the order of conductor `f`. In Cohen's form
    (1975) this is `H(n₀f²) = H(n₀)·c(f)`, the case `k = 2` of his square-class law.
  - Zagier (1975): `θ³ = 12(𝓗|U₄ − 2𝓗)` with `𝓗 = −1/12 + ∑ H(n)qⁿ`.

  The links of ours that reached these results: `Hub.hurwitz_eq_hurwitz_mul_cohenAF` (Cohen's
  formula for every imaginary quadratic field, 30 Nov 2026) gave Hurwitz's recursion for `H` and
  the law at `2`. `PallCount.hurwitzRecAt_prime` (Pall's neighbour count in the Hurwitz order)
  gave the recursion for `r₃`. Together they reached Gauss's reduction to fundamental
  discriminants and Legendre's class.
- **Could parallel.**
  - *Fibre.* `θ³` and `12(𝓗|U₄ − 2𝓗)` are both eigen for `T(p²)` with eigenvalue `1 + p` at odd
    `p`, and both are fixed by stripping `4`. `1 + p` is `1 + p^{2k−3}` at `k = 2`, the Eisenstein
    eigenvalue of `ShimuraKohnen/CohenEisenstein` (`eigen_of_coeff_zero`). Gauss's theorem says the
    two eigenvectors agree on the fundamental classes.
  - *The core (open): Gauss at fundamental discriminants.* Construction sheet in S73-PLAN §22.5.
    (B) Venkov's quaternion route: `r₃(n)` is the number of optimal embeddings of the order of
    discriminant `−4n` (or `−n`) in the Hurwitz order, and Eichler's count is
    `(24/w)h(D)(1 − (D/2))`. (A) θ-invertibility: Gauss becomes class number relations at level
    `4`, which share Kronecker–Hurwitz with the central object. (C) Gauss's ternary correspondence
    with genus theory. (D) Weight-`3/2` Eisenstein series.

### 1.198 Gross's formula at prime level, the definite side: Brandt matrices from theta series for every `m` at 11 and 37, embeddings as vectors of Gross's ternary forms, and Gross's height form split in the Hecke eigenbasis, with `m_D` tabulated (8 Dec 2026)

- **Status.** Lean, standard axioms (202 declarations rechecked by the main session; table and structure-constant
  definitions use a subset). S79 stage G0(a). Commit `624eb3c` (its message says 1.197; the number is 1.198).
  - Files: `TauTrack/GrossZagier/{Embeddings, Brandt37, Orders37, GrossPoints37, GramPrime, Brandt11, Orders11,
    GrossPoints11, Sheet}.lean` (`Sheet` is a header-only construction sheet for G0–G3).
  - Main names: `ncard_embSet_eq`, `root_iff`; `brandtTheta37_mulVec_b`, `qExpansion_cusp37a_coeff_eq_eigA`,
    `qExpansion_cusp37b_coeff_eq_eigB`, `brandtTheta37_two`, `eis37_eq`, **`grossTheta_eq`**,
    **`grossTheta_grossPoint`**, `grossPoint_table`, **`mD_eq_zero`**, `mD_sq_eq_four`; `theta_relation11`,
    `eis11_eq`, `form11_eq`, `brandt11M_mulVec_f`, `brandt11M_three`, **`grossTheta11_eq`**,
    `grossTheta11_grossPoint`, `grossPoint11_table`, **`mD11_eq_zero`**, `mD11_ne_zero`,
    `cube_root_of_unity_O2`.
  - No named inputs.
- **Statement.**
  - *Brandt matrices from theta series.* At 37, `B(m) = r(2m)/2` from S52's four theta series is a Brandt system
    for every `m`. Its degree is `σ₁⁽³⁷⁾(m)`, from `(θ_A + 2θ_B)/2 = −(1/24)·E₂^{(37)}` (TauCeti's
    `correctedE2` and a Sturm bound). The eigenvectors `(0, 1, −1)` and `(2, −1, −1)` have eigenvalues
    `a_m(37a1)` and `a_m(37b1)`. At `m = 2, 3` these are CauchyDirichlet's `brandt37` tables, which are now
    derived. At 11: `3θ₁ = 2θ₂ + θ₁₂`, `θ₁/4 + θ₁₂/6 = −(1/24)·E₂^{(11)}`, `(θ₁ − θ₁₂)/4 = η²(z)η²(11z)`. So the
    eigenvalue on `(1, 1)` is `σ₁⁽¹¹⁾(m)`, and on `(2, −3)` it is `a_m(11a1)`.
  - *Orders and embeddings.* Maximal orders `R₁`, `R₂` in `(−2, −37)` and `O₁`, `O₂` in `(−1, −11)`, with
    `2·nrd` equal to the Gram forms. Generically (`ncard_embSet_eq`), embeddings of `O_D` are counted by vectors of
    Gross's ternary form `2Q − tr²`. Counts are checked by kernel `decide` for `|D| ≤ 120`.
  - *Gross's form split by Hecke.*
    - At 37: `Σ⟨v, B(m)v⟩qᵐ = ((x+y+z)²/3)E + ((y−z)²/2)f_a + ((2x−y−z)²/6)f_b`. For Gross's point
      `c_D = (e₁, e₂, e₂)/2` the `37a1` part vanishes, because `R₂ ≅ R₃`: this is the definite-side reason
      `L(37a1, 1) = 0`. What remains is `(h²/3)E + (m_D²/6)f_b`.
    - At 11: `(6/5)(c₁ + c₂)²E + ((2c₁ − 3c₂)²/5)f₁₁`. With the unit weights `u/4` and `u/6`, this gives
      `⟨c_f, c_f⟩ = u²m_D²/20`.
    - `m_D = 0` exactly at `D = −23, −31, −59, −87, −116` (37 inert) and `D = −47, −103, −119` (11 inert), among
      the tabulated discriminants.
- **Not in Lean.**
  - G0(b), the analytic identity `L(f, 1)L(f ⊗ χ_D, 1)√|D| = κ·⟨c_f, c_f⟩`. The predicted vanishing of
    `L(37b1 ⊗ χ_D, 1)` and `L(11a1 ⊗ χ_D, 1)` at the `m_D = 0` discriminants is `[script]` only. Two routes are in
    `Sheet.lean`: Gross's Rankin–Selberg proof (with G1), or D by D through twisted modular symbols.
  - The class number `h(D) = e₁/2 + e₂` (37) and `u(e₁/4 + e₂/6)` (11): `[script]`. Lean has the embedding counts.
  - Numerics, floats, exploration only: `L(f, 1)L(f ⊗ χ_D, 1)√|D|/m_D²` is constant over 18 discriminants at 37b1
    and 14 at 11a1.
- **Classical link.**
  - Gross, *Heights and the special values of L-series* (1987) §§1–3: optimal embeddings, ternary forms and the
    height form `[memory]`.
  - Eichler: the basis problem at 11 and 37, Brandt matrices and the mass formula; Siegel–Weil in its
    genus-average form for the Eisenstein part.

  Our links reaching them: S52's theta series of the maximal orders at 37 and the corpus's `eq_eta11Form_of_coeff`
  at 11, for the basis problem; TauCeti's `correctedE2` with a Sturm bound, for the mass formula; the generic
  `root_iff`, for embeddings as ternary vectors. No novelty is claimed.
- **Open.**
  - G0(b) by either route.
  - S79 H1 at 37, now that `Heegner/CMPoints` exists; lane E's exact two-law method (1.196) should carry over.
  - G1–G3.
- **Could parallel.** Fibre: one quadratic form carries both sides. The same theta series of the maximal order
  give the Brandt matrices (Hecke side), the mass formula (Eisenstein side) and, through `2Q − tr²`, the
  embeddings (CM side). At 37 the vanishing of the `37a1` part is an isomorphism of orders, `R₂ ≅ R₃`, the
  definite shadow of the sign `−1` in 37a1's functional equation.

### 1.199 `θ³ = ∑ r₃(n)qⁿ` as an identity of lattice series: S73's shells are the fibres of S54's `φ³`, and Jacobi's four squares reads `φ·∑ r₃(n)qⁿ = 1 + 8S(q) − 32S(q⁴)` (8 Dec 2026)

- **Status.** Proved in Lean, with standard axioms (`S73/ThetaCube.lean`; S73-PLAN §22.6). No
  named inputs.
- **Statements.**
  - `phi_pow_three_ser`: `φ³` is the lattice series of `a² + b² + c²` on `(ℤ × ℤ) × ℤ`.
  - `coeff_phi_pow_three`: `coeff n (φ³) = r₃(n)`, with `r₃` S73's shell count
    (`LatticeShells.r3`). In series form, `phi_pow_three`: `φ³ = ∑ r₃(n)Xⁿ`.
  - `phi_mul_r3`: `φ·∑ r₃(n)Xⁿ = 1 + 8S(X) − 32S(X⁴)`, `S = ∑ σ(n)Xⁿ`.
- **Classical link.** Jacobi (1829), four squares. The convolution `r₄ = r₁ ⋆ r₃` is the product
  of theta series. The links of ours that reached it: S54's `ser_mul` (lattice series multiply as
  products of index sets), S56's `phi_pow_four`, and S73's shells.
- **Could parallel.** `φ` is a unit in `ℤ⟦X⟧`, so `phi_mul_r3` determines `r₃`. Gauss for every
  `n` is then equivalent to `φ·∑ G(n)Xⁿ = 1 + 8S(X) − 32S(X⁴)`, which is route A of S73-PLAN
  §22.5. It also joins the two theta languages of the corpus: S54/S56's lattice series and
  S73's shells and Epstein zeta (1.110, 1.193).

### 1.200 Irreducibility for semistable curves over `ℚ`: a Galois-stable line in `E[p]` (`p` odd) has character `1` or `ω`, so `a_ℓ ≡ 1 + ℓ (mod p)` at every good `ℓ ≠ p`; one trace then rules out reducible `E[p]` (8 Dec 2026)

- **Status.** Lean, standard axioms (80 declarations rechecked by the main session). S79 stage K2, item 1.
  - Files: `TauTrack/LargeImage/{Minkowski, LineChar, TateTwist, AtP, Semistable}.lean`.
  - Main names: `eq_one_of_glob_inertia`, `lineChar`, `omegaG`, `lineChar_good`, `inertia_fix_root`,
    `exists_inertia_tateEquiv`, `tate_dichotomy`, `mult_dichotomy_int`, `lineChar_mult`, `ord_dichotomy`,
    `pow_eq_of_stable_line`, `ss_no_line`, `good_dichotomy`, `lineChar_at_p`,
    **`lineChar_eq_one_or_omega`**, **`trace_congr`**.
  - No named inputs. Semistability with a minimal model is `IsCoprime W.c₄ W.Δ` for `W` over `ℤ`, which at each
    `ℓ ∣ Δ` forces multiplicative reduction on a model minimal at `ℓ`.
- **Statement.** Let `W` over `ℤ` have `Δ ≠ 0` and `gcd(c₄, Δ) = 1`, let `p` be an odd prime, and let `P ≠ 0` in
  `E(ℚ̄)[p]` span a `Gal(ℚ̄/ℚ)`-stable line, with character `χ : Gal(ℚ̄/ℚ) → (ℤ/p)ˣ` (`lineChar`).
  - *`ℓ ≠ p`, good:* `χ` is trivial on `I_ℓ` (lane C's `glob_fix`, Néron–Ogg–Shafarevich pulled back to `Gal(ℚ̄/ℚ)`).
  - *Multiplicative, at any `ℓ`, split or not:* TauCeti writes `E` as a quadratic twist of the Tate curve `E_q`. The
    twisting element is a root of a polynomial with unit discriminant, so inertia fixes it, and `E(K̄) ≃ E_q(K̄)`
    commutes with `I_ℓ`. The FL round's `tateAlgClHom` (`K̄ˣ → E_q(K̄)`, onto, equivariant, kernel `q^ℤ`) then gives
    `χ|I_ℓ ∈ {1, ω}`. The non-split case needs no separate argument.
  - *`p` good:* ordinary, through 1.191's connected–étale sequence, `χ|I_p ∈ {1, ω}`; supersingular, no
    `I_p`-stable line exists. 1.191 gives `σ ∈ I_p` of exact order `p² − 1` on `E[p]`. A stable line forces
    `T^{(p−1)p} = 1` on a group of order `p²` and exponent `p` (`pow_eq_of_stable_line`), and
    `p² − 1 ∤ (p − 1)p`.
  - *Global:* `χω^{−a}` is unramified everywhere for the right `a ∈ {0, 1}`, so it is trivial by S56's Minkowski
    (`eq_one_of_forall_inertia`, transported through `τ_v = φ_v⁻¹ ∘ ι_ℓ`): `χ = 1` or `χ = ω`.
  - *Congruence:* at a good `ℓ ≠ p`, lane C's `glob_rel` gives `σ² − a_ℓσ + ℓ = 0` on `E[p]` for an arithmetic
    Frobenius lift `σ`, and `χ(σ) ∈ {1, ℓ}`; either value gives `a_ℓ ≡ 1 + ℓ (mod p)`. The Weil pairing is not
    needed.
  - Contrapositive: one good `ℓ` with `a_ℓ ≢ 1 + ℓ (mod p)` makes `E[p]` irreducible. For 11a1 and 37a1,
    `a₂ = −2` rules out every odd `p ≠ 5`; for 37a1, `a₃ = −3` rules out `p = 5` too (not yet stated in Lean).
- **Not in Lean.** The other character `ω/χ` (Weil pairing); the transvection and `GL₂(𝔽_p)` (items 2, 3).
- **Classical link.** Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques* (1972) §5.4,
  Prop. 21, and Mazur (1978): a reducible `E[p]` for semistable `E/ℚ` has characters `1` and `ω` `[memory]`. Tate's
  `p`-adic uniformization; Serre's fundamental character of level 2 at supersingular `p`.

  Our links reaching it: S56's Minkowski (`eq_one_of_forall_inertia`); lane C's `glob`/`iota` (1.188) joining
  TauCeti's local Galois groups to `Gal(ℚ̄/ℚ)`; the FL round's `tateAlgClHom` (1.179); 1.191's formal-group
  description of `E[p]` at `p`; TauCeti's quadratic-twist existence. The route is Serre's; the pieces are ours.
  Absence, 8 Dec 2026 (lane A's listing): octo (scope everything) found Mathlib transvections and `SL₂` generators,
  no irreducibility or large-image theorem; TauCeti `TateCurve/*` and `GaloisRepresentation/*` grep found no such
  theorem (`NonsolvableImage` and `ProjectiveImageSandwich` not yet read); morley-smith-formal `origin/main` none.
  No novelty is claimed.
- **Open.** Item 2: a transvection in `I_ℓ` when `p ∤ v_ℓ(Δ)`; irreducible + transvection ⇒ `SL₂(𝔽_p)`;
  `det = ω` ⇒ `GL₂(𝔽_p)`. Item 3: the corollaries for 11a1 and 37a1, checked against lane E's `ShaThree11`.
- **Could parallel.** Fibre: inertia at each place sees `E[p]` through one object, the Tate parametrization at bad
  places and the formal group at `p`, and Minkowski closes the local-global gap. The same shape applies
  wherever a residual representation is reducible with known local shapes: S74's congruence mod 691 is `ρ̄_Δ`
  reducible with characters `1` and `ω^{11}`.

### 1.201 Local property (iv) proved by explicit twists: inertia at 2 acts on `V_ℓ(E_i)` through `μ₄` and at 3 on `V_ℓ(E_ρ)` through `μ₆`, so `(⋀⁴V_ℓ)^{I_p}` has dimension 20 at 2 and 3 with no hypothesis (8 Dec 2026)

- **Status.** Lean, standard axioms (87 declarations rechecked by the main session). Discharges the last named
  input of 1.188.
  - Files: `TauTrack/HodgeRho/{InertiaTwistTwo, InertiaTwistThree}.lean`; sheet `docs/CS-INERTIA-IV.md` (TauCeti
    listing at pin 0ebf08e, 8 Dec 2026, in §1).
  - Main names: `act_some`, `glob_sq_neg`, `exists_inertia_moves`, **`hdiag_two`**,
    **`finrank_inertia_two_actual`**; `act_some3`, `exists_inertia_moves3`, `fix_of_cube`, **`hdiag_three`**,
    **`finrank_inertia_three_actual`**.
  - No named inputs. `hdiag_two` and `hdiag_three` have exactly the form of 1.188's (iv).
- **Statement.**
  - *At 2.* Over `ℚ₂(i)` with `δ⁴ = 1 + 2i`, the change of variables `u = (1 + i)/δ`, `r = 1/δ²`, `s = i/δ`,
    `t = (1 + 3i)/δ³` takes `E_i` to a model with unit discriminant `−(1 + 2i)³`. TauCeti's good-reduction lemma
    then gives `σx = (δ/σδ)²x`, `σy = (δ/σδ)³y` for `σ ∈ I(ℚ₂(i))` on points of odd order. If `σ` moves
    `√(1 + 2i)`, it acts as `[±i]`, an element of `μ₄`; so `ρ_i(g)² = −1` and `ρ_i(g) ≠ ±1`. Such a `σ` exists:
    `(√(1 + 2i) − i)/(1 + i)` is a root of the Eisenstein polynomial `X² + (1 + i)X + (i − 1)`. It fixes `i`.
  - *At 3.* Over `ℚ₃(λ)`, `λ² = −3`, with `β³ = η² = 4λ³`, a change of variables takes `E_ρ` to
    `y² = x³ + λx² − x` with `Δ = 16`. Inertia acts as `±[ω]`, `ω = β/σβ`, an element of `μ₆`; if `σ` moves `β`
    then `ω` is a primitive cube root of unity and `ρ_ρ(g) ≠ ±1`. Such a `σ` exists: `λ²/(β − λ)` is a root of the
    Eisenstein cubic `X³ − λX² − λ²X + λ`. It fixes `ρ`, since `μ₃ ⊂ ℚ₃(√−3)`.
  - *Transport.* An isomorphism `K̄ ≅ ℚ̄_p`, TauCeti's `RingEquiv.mem_inertiaSubgroup_iff_of_semiconj`, and `glob`.
  - *Consequences.* With 1.188: `dim (⋀⁴V_ℓ)^{I_2} = 20` for `ℓ ≠ 2` and `dim (⋀⁴V_ℓ)^{I_3} = 20` for `ℓ ≠ 3`,
    unconditionally; 1.188's bad Euler factors `(1 − p²X)¹⁴(1 + p²X)⁶` at 2 and 3 now rest on no hypothesis (the
    composed statements `euler_two`/`euler_three` with `hdiag` supplied are one line each; not yet stated).
- **Not in Lean.** The `H²` inertia invariants; the image of inertia as a whole (`Q₈` at 2, order 6 at 3), of which
  only the elements used are constructed.
- **Classical link.** Serre and Tate, *Good reduction of abelian varieties* (1968) §2; Silverman AEC VII §7 and
  X §5; Kraus (1990), the image of inertia at 2 and 3; Serre, *Local Fields* I §6 for Eisenstein polynomials
  `[memory]`. The conductor exponents behind (iv): the Hecke characters of 32a2 and 27a3 have conductors `(1 + i)³`
  and `(√−3)² = (3)` (LocalInertia's docstring, corrected from `(√−3)³`).

  Our links reaching it: explicit quartic and sextic twists to good models in place of the comparison with
  `Aut(Ẽ)`; an Eisenstein polynomial in place of computing the image of inertia; 1.188's `glob` to carry the local
  element to `Gal(ℚ̄/ℚ)`. No novelty is claimed.
- **Open.** The composed unconditional Euler factors; the `H²` analogue; Rankin–Selberg `L(f₁₆ ⊗ f₂₇)`.
- **Could parallel.** Fibre: a twist that reaches good reduction tells inertia's action at once. Lane A's
  `exists_inertia_tateEquiv` (1.200) does the same at multiplicative places with the Tate curve: there the twist
  is quadratic and unramified, here it is quartic or sextic and wild, and both read inertia off a coordinate change.

### 1.202 The Jacobi Poincaré series `P^J ∈ J^cusp_{10,1}` at `(n, r) = (1, 0)` in Lean: convergence, holomorphy, both Jacobi laws, `c(n, r) = 0` for `4n − r² ≤ 0`, its plus form `P₄ = β·h`; the torus-fibre unfolding (8 Dec 2026)

- **Status.** Lean, standard axioms (129 declarations rechecked by the main session).
  - Files: `TauTrack/ShimuraKohnen/{PoincareJacobi, PoincareExpansion, PoincareUnfold}.lean`.
  - Main names: `exists_majorant`, `differentiableAt_pjSeries`, `pjFun_modular`, `pjFun_elliptic`,
    `norm_pjSeries_le_decay`, `hasSum_coefJ`, `coefJ_pjFun_eq_zero`, **`pjJacobi`**, `pjPlus`,
    **`exists_pjPlus_eq_smul_hTen`**, `fibInv`, `jdens_jslash`, **`hasSum_fib_pjFun`**.
  - No named inputs. This is steps (p1)–(p4) of 1.195's sheet `PoincareFour`, towards removing (H).
- **Statement.**
  - *The series.* The seed `φ₀(τ, z) = Σ_t e((1 + t²)τ + 2tz)` (the Heisenberg translates of `e(τ)`), slashed by
    `γ` over coprime pairs `(c, d)` up to sign: `P^J = Σ_{(c,d)} φ₀|_{10,1}γ`. On every compact subset of
    `ℍ × ℂ` the terms are bounded by a summable majorant (`exists_majorant`), so `P^J` is holomorphic in both
    variables (`differentiableAt_pjSeries`, by Osgood's lemma through `Fin 2 → ℂ`). The slash is an action
    (`jslash_mul`), which gives the modular law at every `γ ∈ SL₂(ℤ)` (`pjFun_modular`); the elliptic law is
    termwise (`pjFun_elliptic`).
  - *The cusp.* For `|u| ≤ 1`, `v ≥ 1`: `|P^J(τ, z)| ≤ e^{2πy²/v}·β(v)·S₈` with `β(v) → 0` and `S₈ = Σ ‖(c, d)‖^{−8}`
    (`norm_pjSeries_le_decay`). The Fourier coefficients (`hasSum_coefJ`) are then independent of `v` and bounded by
    `β(v)S₈` up to a factor that stays bounded, so `c(n, r) = 0` whenever `4n − r² ≤ 0` (`coefJ_pjFun_eq_zero`).
  - *The forms.* `pjJacobi : JacobiForm 10 1`; the corpus's `toPlusCuspForm` sends it to `pjPlus ∈ S⁺_{19/2}`, and
    `S⁺_{19/2} = ℂ·h` gives `P₄ = β·h` with both theta components proportional (`exists_pjPlus_eq_smul_hTen`).
  - *The fibre unfolding.* With `fib G (τ) = ∫₀¹∫₀¹ G(a + bτ) da db` and the density
    `ρ(φ, ψ) = φψ̄·v¹⁰e^{−4πy²/v}`: the fibre integral is `SL₂(ℤ)`-equivariant (`fibInv`; `S`, `T` directly, then
    closure induction), the density is invariant under slashing both entries (`jdens_jslash`) and lattice-periodic,
    and for every `Ψ` with the Jacobi laws of weight 10, index 1 and continuous in `z`,
    `fib ρ(P^J, Ψ)(τ) = Σ_{(c,d)} fib ρ(φ₀, Ψ)(γτ)` (`hasSum_fib_pjFun`).
- **Not in Lean.**
  - (p5) theta orthogonality: `∫₀¹∫₀¹ θ_μθ̄_ν e^{−4πb²v} da db = δ_{μν}/(2√v)` for the index-1 thetas, which turns
    `hasSum_fib_pjFun` into a statement about `Σ_μ P_μȲ_μ`.
  - The `SL₂` unfolding to `⟨P₄, h⟩ = κ_J·c̄_h(4)` (the strip step exists: `LiftUnfold.integral_strip_eq_fdo_tsum`),
    and so the value of `β`.
  - (p6)–(p7): `⟨P₄, Φ*f⟩ = ⟨ΦP₄, f⟩` by 1.187's adjointness, and the unfolding of `P₄` against `A = Φ*(ΔE₆)`.
- **Classical link.** Eichler and Zagier (1985) §5 (Jacobi Poincaré series, `P_{n,r}` reproducing `c(n, r)`), Gross,
  Kohnen and Zagier (1987) §II `[memory]`; Petersson's unfolding for Jacobi forms over the Heisenberg torus.

  Our links reaching classical results: the corpus's Siegel `JLaw` and `jLaw_of_S_T`; the corpus's
  `toPlusCuspForm` and Kohnen's isomorphism at `λ = 9` (1.183), which make `P₄ = β·h` immediate once `P^J` is a
  Jacobi form; Mathlib's `EisensteinSeries.summable_one_div_norm_rpow` for `S₈` and `jacobiTheta₂_term` for the seed.
  No novelty is claimed.
- **Open.**
  - (p5), the `SL₂` unfolding, then (p6)–(p7).
  - *Wall candidate in (p7), not declared.* Unfolding `P₄` against `A = Φ*f` needs
    `∫_strip e^{−2πv}|A₀|v^{15/2} dμ < ∞`. The invariance of `(|A₀|² + |A₁|²)v^{19/2}` bounds the `c ≠ 0` terms by
    about `v·|A|` near the cusp, so it needs `|A(τ)| = O(v^{−ε})`; the corpus has only `|A| ≤ C√v`
    (`integrableOn_adjMu`). Classical path, being attempted: the `a = 0` part of the kernel integrates to zero
    against the cusp form `f` (its constant term in `x` vanishes), which gives the cusp decay of `Φ*f`.
- **Could parallel.** Fibre: the torus integral is `SL₂(ℤ)`-equivariant (`fibInv`), so every Jacobi Petersson product
  unfolds to a strip integral of a theta-weighted product. The same three lemmas serve Poincaré series at other
  `(n, r)`, other indices `m` (the density's `e^{−4πmy²/v}`), and the Jacobi Eisenstein series of 1.183.

### 1.203 Large image for semistable curves over `ℚ`: `ρ̄_{E,p}` is onto `GL(E[p])` for odd `p` given one good trace `a_ℓ ≢ 1 + ℓ` and one multiplicative prime `r` with `p ∤ v_r(Δ)`, `r = p` allowed; 11a1 for odd `p ≠ 5`, 37a1 for every odd `p` (8 Dec 2026)

- **Status.** Lean, standard axioms (71 declarations rechecked by the main session). S79 stage K2, items 2 and 3.
  - Files: `TauTrack/LargeImage/{Transvection, TateTransvection, GaloisImage, Curves}.lean`; `TateTwist.lean`
    gains `|q| = |j(E)|⁻¹` in `exists_inertia_tateEquiv`.
  - Main names: **`eq_top_of_transvection`**, `exists_root_fixed`, `not_forall_inertia_fix`,
    **`exists_inertia_move`**, `tate_unipotent`, `exists_inertia_transvection`, `galRep`, **`det_galRep`**,
    `galRep_irreducible`, **`galRep_surjective`**, `exists_gal_eq_addEquiv`, `frobeniusTrace_baseChange_zmod`,
    **`galRep_surjective_11a1`**, **`galRep_surjective_37a1`**, `exists_gal_eq_addEquiv_11a1`,
    `exists_gal_eq_addEquiv_37a1`, `galRep_irreducible_three_11a1`.
  - No named inputs. The hypotheses of `galRep_surjective` are checkable facts about `W/ℤ`: `p` odd, `Δ ≠ 0`,
    `gcd(c₄, Δ) = 1` (semistable), a prime `ℓ ≠ p` with `ℓ ∤ Δ` and `a_ℓ ≢ 1 + ℓ (mod p)`, a prime `r ∣ Δ` with
    `p ∤ v_r(Δ)`; the curve corollaries discharge all of them.
- **Statement.**
  - *Group theory* (`eq_top_of_transvection`). A subgroup `H ≤ GL(V)`, `dim V = 2` over `𝔽_p`, with no stable line,
    containing a transvection, and with `det : H → 𝔽_p^×` onto, is all of `GL(V)`. The proof generates `SL(V)` by
    an explicit `U·L·U` decomposition.
  - *The transvection at a multiplicative prime, wild case included* (`exists_inertia_move`). If `p ∤ v_ℓ(q)`, some
    `σ` in the inertia group of `ℚ_ℓ` fixes `μ_p` and moves `q^{1/p}`, for every prime `ℓ`, `ℓ = p` included.
    Otherwise `τ ↦ τx/x` is a coboundary on inertia (since `ε ↦ σ₀ε/ε` is onto `μ_p`), so some `p`-th root of `q`
    lies in `ℚ_ℓ^ur`; with `s·v(q) + t·p = 1` that gives a `p`-th root of a uniformizer in `ℚ_ℓ^ur`, against
    TauCeti's irreducibility of `X^p − π` over the maximal unramified extension. Through the Tate curve
    (`tate_unipotent`) such `σ` acts on `E[p]` as a transvection (`exists_inertia_transvection`).
  - *The global representation.* `galRep : Gal(ℚ̄/ℚ) →* GL(E[p])` on TauCeti's `torsionBy`; `det ∘ galRep = ω`
    by TauCeti's Weil pairing and `LinearMap.det_eq_of_compl₁₂_self_eq_smul_of_separatingLeft`; irreducibility
    from 1.200's `trace_congr`; then `galRep_surjective`, and in additive form `exists_gal_eq_addEquiv`: every
    additive automorphism of `E[p]` is the action of some `σ`.
  - *The curves.* `a_ℓ = ℓ − #{affine points mod ℓ}` for any `W/ℤ`, so `a₂(11a1) = a₂(37a1) = −2`,
    `a₃(37a1) = −3` by `decide`. 11a1: `ℓ = 2`, `r = 11`, `v₁₁(Δ) = 5`, so every odd `p ≠ 5`, `p = 11` included.
    37a1: `ℓ = 2` (`ℓ = 3` at `p = 5`), `r = 37`, `v = 1`, so every odd `p`, `p = 37` included.
  - *Cross-check.* At `p = 3` for 11a1, the no-stable-line statement also follows from lane E's `ψ₃` argument
    (1.189's `xCoord_notMem_range_of_three_nsmul_eq_zero`); the two routes agree.
- **Not in Lean.**
  - `p = 2` (`trace_congr` needs `p` odd); the reducibility of `E[5]` for 11a1 (the rational 5-torsion point of
    `ElevenFive/Torsion` lives on a curve not defeq to this one).
  - The restriction to `G_K` for K1; the bridge to TauCeti's `TorsionCoeff` form of K1's hypothesis.
  - `ℓ`-adic surjectivity (TauCeti's Serre lifting lemma in `Padics/SpecialLinearGroup/Lifting` would give it for
    `ℓ ≥ 5`).
- **Classical link.** Serre (1972) §5.4 Prop. 21 (irreducible, a transvection and `det = ω` give `GL₂(𝔽_p)`) and
  §5.5 (conductor 11 for `p ≠ 5`; 37a1) `[memory]`; Silverman, *Advanced Topics* V.6 (the Tate curve's inertia
  moves `q^{1/p}` when `p ∤ v(q)`); Silverman III.8 (`det = ω`).

  Our links reaching classical results: 1.200's trace congruence for irreducibility; our Tate-curve twist
  (`TateTwist`) for the transvection at both tame and wild multiplicative primes, by a coboundary argument rather
  than the tame Kummer character; TauCeti's Weil pairing for the determinant. All classical, by classical routes.
  No novelty is claimed. Absence of a large-image theorem, 8 Dec 2026: TauCeti `GaloisRepresentation/`
  (`NonsolvableImage`, `ProjectiveImageSandwich` are not large-image results), `TateCurve/Torsion/WildInertia`
  (prime-to-`p` torsion only); `git grep` of morley-smith-formal `origin/main` for transvection, large image,
  `galRep` found no `E[p]` result.
- **Open.** `G_K` restriction and the `TorsionCoeff` bridge (for K1, lane E); `p = 5` for 11a1; `p = 2`;
  `ℓ`-adic surjectivity.
- **Could parallel.** Fibre: a multiplicative prime with `p ∤ v(Δ)` gives a transvection, at `ℓ = p` too, and one
  trace gives irreducibility; so surjectivity for any semistable curve is two finite checks. The same pair serves
  every curve of the corpus's BSD ladder (S51's ranks 0–3, 389a1) and the Kolyvagin primes of K1.

### 1.204 The Euler product of `L(H⁴(E_i² × E_ρ²))` at every prime, with the factors at 2 and 3 equal to the Galois factors `det(1 − Xφ | (⋀⁴V_ℓ)^{I_p})`; `L(f₁₆ ⊗ f₂₇, s) = L_K(Ψ², s)` over `ℚ(ζ₁₂)` at every prime, absolutely convergent past the edge and non-zero on `Re s ≥ 3` (8 Dec 2026)

- **Status.** Lean, standard axioms (58 declarations rechecked by the main session).
  - Files: `TauTrack/HodgeRho/{EulerActual, RankinPsiSq}.lean`.
  - Main names: `euler_two_actual`, `euler_three_actual`, `bell_h4AF_two`, `bell_h4AF_three`, `eulerPoly`,
    **`eulerFactor_two`**, **`eulerFactor_three`**, **`LH4Fourfold_eulerFactor_all`**;
    `psiCHom_span_coord_eq_zero`, `chiFour_mul_chiThree`, **`psiSqPS_mul_bell_abAF`**,
    **`normCoeff_psiSq_eq_rsAF`**, `abAF_eq`, `summable_abAF`, `LRS`, `hasSum_rsAF`, **`LRS_eq_mul`**,
    `differentiableAt_LRS`, `LRS_ne_zero`.
  - No named inputs. The Galois statements carry the CM eigenbases of 1.188 as parameters; they exist
    (`FourfoldGalois`'s eigenbasis lemmas), and the conclusions hold for every choice.
- **Statement.**
  - *Euler factors at 2 and 3.* With 1.201's (iv), 1.188's bad factors hold outright (`euler_two_actual`,
    `euler_three_actual`). On the analytic side, the Bell series of 1.175's `h4AF` inverts
    `eulerPoly q = (1 − qX)¹⁴(1 + qX)⁶ ∈ ℤ[X]` for `q = 4` at 2 and `q = 9` at 3. `eulerFactor_two` and
    `eulerFactor_three` say the same integer polynomial is `det(1 − Xφ)` on `(⋀⁴V_ℓ)^{I_p}` for every Frobenius
    lift `φ` and every basis. So the analytic local factor is the Galois local factor at the bad primes.
  - *Every prime.* `LH4Fourfold_eulerFactor_all`: on `Re s > 3`, `L(H⁴, s)` is the Dirichlet series of `h4AF`, whose
    Bell series inverts `Λ⁴` of the Frobenius eigenvalues at every `p ≥ 5`, `eulerPoly 4` at 2 and `eulerPoly 9` at
    3. This discharges 1.175's "`Λ⁴` at `p = 2, 3`; `Ψ²` at 2 and 3".
  - *Rankin–Selberg as a Hecke L-function.* `f₁₆ = η(4z)⁶` (character `χ₋₄`) and
    `f₂₇ = η(3z)²η(9z)²Θ_{A₂}(3z)` (character `χ₋₃`), both of weight 3. `Ψ` vanishes on the primes above 2 and 3, and
    the local Rankin identity holds at every prime:
    `L_p(Ψ²)·Σ_k a_{p^k}b_{p^k}X^k = 1 − χ₁₂(p)p⁴X²`, with `χ₋₄χ₋₃ = χ₁₂` at every prime (both sides 0 at 2, 3).
    Hence `Σ_{N𝔞=n} Ψ²(𝔞) = Σ_{m²d=n} χ₁₂(m)m⁴ a_d b_d` for every `n` (`normCoeff_psiSq_eq_rsAF`).
  - *Analysis.* `L(s) = L_K(Ψ², s − 1)` (the corpus's `heckePsiSq`). On `Re s > 3`:
    `L(s) = L(χ₁₂, 2s − 4)·Σ aₙbₙn^{−s}` (`LRS_eq_mul`), and `Σ aₙbₙn^{−s}` converges absolutely by inverting the
    square-supported factor (`abAF = sqMuAF * rsAF`), with no Ramanujan–Deligne bound. `L` is holomorphic on
    `Re s > 11/4` (Hecke cancellation in the lattice-point count) and has no zero on `Re s ≥ 3`.
- **Not in Lean.**
  - The functional equation `s ↦ 5 − s` and the continuation of `L(f₁₆ ⊗ f₂₇)` to `ℂ`.
  - The `H²` inertia invariants `(⋀²V_ℓ)^{I_2}` (lane C's hand count: dimension 9, unchecked) and the factor they
    give.
  - The étale cycle-class comparison of 1.194.
- **Classical link.** Rankin (1939) and Selberg (1940); for CM forms, `f₁₆ ⊗ f₂₇` is the induction of the product
  of the two Hecke characters, so `L(f₁₆ ⊗ f₂₇) = L_K(Ψ²)` over the compositum `ℚ(ζ₁₂)` (Shimura 1976) `[memory]`;
  the local factors at bad primes as inertia invariants: Serre (1970), Serre–Tate (1968) `[memory]`.

  Our links reaching classical results: S69's `LocalRankin` and `rsSeq` (the local identity), FourfoldEuler's
  `psiSqPS` and `localIdentityPsiSq`, AlphaBetaLocal's ramified factor, `Dedekind.Ramanujan`'s `sqLift`, and
  FourfoldEdge's `heckePsiSq`, whose lattice-point continuation replaces the unfolding; 1.201's explicit twists for
  the Galois side. No novelty is claimed.
- **Open.** The functional equation of `L(f₁₆ ⊗ f₂₇)`; `(⋀²V_ℓ)^{I_2}`.
- **Could parallel.** Fibre: for two CM forms the Rankin–Selberg series is a Hecke L-series of the compositum, so its
  analytic properties come from counting lattice points rather than from unfolding. The same applies to every pair
  among the corpus's CM forms (`f₁₆`, `f₂₇`, and the weight-2 CM newforms of conductors 27, 32, 36 and 64) and to
  `L(Sym²)` of a CM form.

### 1.205 Kolyvagin's argument, Layer A in part: the abstract bound `Sel = k·κ₁`; the local step at a Kolyvagin prime, `(H¹(K_λ, E[p]), H¹_ur)` a Lagrangian involution under `Gal(K_λ/ℚ_ℓ)`; reciprocity on a finite set of places; what a surjective `ρ̄_p` gives over `K` (8 Dec 2026)

- **Status.** Lean, standard axioms or fewer (134 declarations rechecked by the main session; `conjCoeff` and two
  companions use `propext`, `Quot.sound`; `conj_mem_of_normal` only `propext`). S79 stage K1, Layer A without step C.
  - Files: `TauTrack/Kolyvagin/{KolyvaginArgument, LagrangianEigen, LocalAtKolyvaginPrime, ConjugationAction,
    Conjugation, LocalInvolution, LocalGlobal, Reciprocity, RhoBar, Surjective}.lean`.
  - Main names: **`KolyvaginArgument.sel_eq_span`**, `LagrangianInvolution.eq_zero_of_pairing_eq_zero`,
    `LagrangianInvolution.of_finrank`, `finrank_unramified_le_two`, `lagrangianInvolution_unramified`,
    `galoisConj`, `galoisConj_galoisConj`, **`localTateWeilPairing_galoisConj`**, `galoisConj_mem_unramified`,
    `exists_mem_unramified_evalH1_eq`, **`lagrangianInvolution_galoisConj`**,
    `lagrangianInvolution_galoisConjOf`, **`torsionRes_galoisConj`**, **`sum_localTateWeilPairing_eq_zero`**,
    `RhoBarSurjective`, `exists_smul_eq_sq_of_rhoBarSurjective`, `exists_smul_eq_neg`,
    `eq_bot_or_eq_top_of_smul_mem`, `exists_eq_smul_of_commute`, `eq_top_of_forall_relation`.
  - No named inputs. `KolyvaginArgument` is a structure of hypotheses of the abstract theorem; Layer A's
    assembly is to discharge every field for `E/K`. The local theorems take the Kolyvagin-prime conditions as
    hypotheses (`Φ²` a Frobenius of `K_λ`, inertia trivial on `E[p]`, `Φ` an involution of `E[p]` other than `±1`),
    which step C discharges at the primes Chebotarev provides.
- **Statement.**
  - *The abstract bound* (`sel_eq_span`). Over a field with `2 ≠ 0`: a space `H` with an involution `τ`, a subspace
    `Sel`, localizations `loc_ℓ` into Lagrangian involutions `(V_ℓ, U_ℓ)`, and classes `κ₁, κ_ℓ, κ_{ℓ₁ℓ₂}` with
    (A1) `0 ≠ κ₁ ∈ Sel`, (A2) alternating `τ`-signs, (A4) `loc κ ∉ U` where the previous class localizes nonzero,
    reciprocity against `Sel`, and the Chebotarev property for two independent eigenvectors. Then `Sel = k·κ₁`.
  - *The local step.* For a `τ`-stable `U` containing its own orthogonal, with each eigenspace in `U` at most a line,
    `δ`-eigenvectors `x ∈ U`, `y ∉ U` with `B x y = 0` force `x = 0`. At a finite extension `F/ℚ_ℓ`, `ℓ ≠ p`:
    `H¹_ur(F, E[p])` contains its orthogonal (TauCeti's unramified duality) and has dimension `≤ 2`.
  - *The involution at a Kolyvagin prime.* `Gal(F/k)` acts on `H¹(F, E[p])`; the local Tate pairing is invariant
    (our argument: restriction of the Brauer group is onto, so `Br F` is fixed). It preserves `U`, and evaluation at
    `Φ²` intertwines it with `Φ` on `E[p]`, so it is not `±1` on `U`. Hence `(H¹(K_λ, E[p]), U)` is a
    `LagrangianInvolution` (`lagrangianInvolution_galoisConj`). Localization commutes with the action for every
    commuting square of separable-closure embeddings (`torsionRes_galoisConj`), and such a square always exists.
  - *Reciprocity.* For `K` with no real place, if `⟨a_v, b_v⟩_v = 0` outside a finite `S`, then
    `Σ_{v∈S} ⟨a_v, b_v⟩_v = 0` (from TauCeti's global reciprocity for the Weil cup product).
  - *Large image over `K`.* If `ρ̄_p : G_ℚ → Aut(E[p])` is onto and `[K : ℚ] = 2`, the square of every automorphism
    of `E[p]` is realised in `G_K` (`exists_smul_eq_sq_of_rhoBarSurjective`). From squares alone, for `p` odd: some
    element acts as `−1` (Sah), `E[p]` is irreducible, its commutant is the scalars (Schur), and a stable subspace of
    `E[p]²` with no scalar relation is everything (the joint image).
- **Not in Lean.** Step C: global-to-local Frobenius (C1), `Φ²` a Frobenius of the unramified quadratic `K_λ`
  (C2), inertia trivial on `E[p]` at good `λ ∤ p` (C3), the eigenvalue conditions (C4), the field cut out by two
  classes and the joint Chebotarev step (C5), infinitely many such primes (C6); then the assembly
  `Sel_p(E/K) = 𝔽_p·κ₁`. Layer B (the Heegner system) is not started.
- **Classical link.** Kolyvagin (1988–1990); Gross, *Kolyvagin's work on modular elliptic curves* (1991), whose
  depth-two argument with the sign decomposition under complex conjugation this follows `[memory]`; Mazur–Rubin,
  *Kolyvagin systems* (2004) for the general framework `[memory]`; Sah's lemma; Tate local duality.

  Our links reaching classical results: TauCeti's unramified duality, global reciprocity and restriction maps,
  used as given; the abstract `LagrangianInvolution`, which isolates the one linear-algebra fact the local step
  needs; the invariance of the local pairing through the surjectivity of `Br` restriction rather than
  corestriction; the "squares realised in `G_K`" form of large image, which gives Sah, Schur and the joint image
  without computing the image of `G_K`. No novelty is claimed.
- **Open.** Step C (C1–C6) and the assembly; Layer B; K3.
- **Could parallel.** Fibre: a Lagrangian involution with lines as eigenspaces kills any isotropic eigenvector paired
  to zero against a non-unramified one. The same structure is the local step of every Euler-system bound (Heegner
  points, Kato's elements, Kolyvagin systems in Mazur–Rubin's sense), and in the corpus's language a quadratic
  space with an orthogonal involution: S49's parity and the null-cone configuration.

### 1.206 Large image in Kolyvagin's form: `ρ̄_p` onto in TauCeti's `TorsionCoeff` coefficients for 11a1 (odd `p ≠ 5`) and 37a1 (odd `p`), not onto for 11a1 at `p = 5`; onto over `ℚ(√d)` whenever `d` has odd valuation at some prime `q ≠ p`, so over `ℚ(√−7)` at 3 and `ℚ(√−2)` at 7 (8 Dec 2026)

- **Status.** Lean, standard axioms (37 declarations rechecked by the main session). S79 stages K2/K1 interface.
  - Files: `TauTrack/LargeImage/{TorsionCoeffBridge, QuadraticImage}.lean`.
  - Main names: `sepTorsEquiv`, `sepTorsEquiv_smul`, **`torsionCoeff_surjective`**,
    `galRep_surjective_of_torsionCoeff`, **`torsionCoeff_surjective_11a1`**, **`torsionCoeff_surjective_37a1`**,
    `point11Five`, **`galRep_not_surjective_11a1_five`**, `not_torsionCoeff_surjective_11a1_five`,
    `exists_transvection_sq`, `galRep_stabilizer_surjective`, **`torsionCoeff_surjective_quadratic`**,
    `torsionCoeff_surjective_11a1_three_quadratic`, `torsionCoeff_surjective_11a1_seven_quadratic`.
  - No named inputs. The conclusions are lane E's `RhoBarSurjective` (1.205) for `W/ℚ` and for `W/K`, checked to
    elaborate against `Kolyvagin/RhoBar` with no restating.
- **Statement.**
  - *The bridge.* `E(ℚˢ)[p] ≃ E(ℚ̄)[p]` (injective, `p²` points on both sides), equivariant along TauCeti's
    `absoluteGaloisGroupRestrictEquiv`; so 1.203's `galRep` onto is equivalent to "every additive automorphism of
    `W.TorsionCoeff p` is some `σ ∈ G_ℚ`". Instances: 11a1 at odd `p ≠ 5`, 37a1 at odd `p`.
  - *Sharpness at 5.* The corpus's rational point `(5, 5)` of `ElevenFive` lies in `E(ℚ̄)[5]`, nonzero and fixed by
    Galois; `−1` would have to fix it, so `ρ̄₅(11a1)` is not onto, in both forms.
  - *Over a quadratic field.* If `ρ̄_p` is onto, `p` odd, `α² = d ≠ 0`, and `v_q(d)` is odd at a prime `q ≠ p`, then the
    stabilizer of `α` maps onto `GL(E[p])`. Every `σ` sends `α ↦ ±α`, so `σ²` fixes `α`; squares of transvections are
    transvections with no stable line (`exists_transvection_sq`); inertia at `q` moves `√d` (1.203's
    `exists_inertia_move` with exponent 2) and fixes `μ_p` (`q ≠ p`), so `ω` stays onto on the stabilizer; then
    1.203's `eq_top_of_transvection`. Transported through TauCeti's `galoisSubgroupEquiv`,
    `separableClosureAlgEquiv` and `torsionCoeffBaseChange`, this is `RhoBarSurjective (W⁄K) p` for `K = ℚ(β)`,
    `β² = d`. Instances for 11a1: `(K, p) = (ℚ(√−7), 3)` with `q = 7`, and `(ℚ(√−2), 7)` with `q = 2`.
- **Not in Lean.** The quadratic fields not covered: `ℚ(i)`, `ℚ(√p)`, `ℚ(√−p)` (no prime `q ≠ p` with odd
  valuation); the cyclotomic-subfield argument would cover all `K ≠ ℚ(√p*)`.
- **Classical link.** Serre (1972) §5 `[memory]`: surjectivity survives restriction to a quadratic field not
  inside `ℚ(μ_p)`; the reducibility of `E[5]` for 11a1 from its rational 5-torsion (Mazur's isogeny classification
  at 11) `[memory]`.

  Our links reaching classical results: "`K ⊄ ℚ(μ_p)`" read through ramification, with our wild/tame
  `exists_inertia_move` in place of the Galois theory of `ℚ(μ_p)`; squares of transvections in place of the
  commutator subgroup `SL₂(𝔽_p)`; TauCeti's separable-closure identifications for the transport. No novelty is
  claimed.
- **Open.** The excluded quadratic fields; the Kolyvagin pieces assigned to lane A next (Sah's lemma with
  inflation–restriction for C5, the complex-conjugation witness).
- **Could parallel.** Fibre: a ramified prime of `K` away from `p` keeps both the transvection and the determinant;
  the same argument gives large image over any extension of exponent 2 ramified away from `p`, which is where the
  Kolyvagin fields `K(n)` live.

### 1.207 Two pieces of Kolyvagin's step C: restriction `H¹(G_K, E[p]) → H¹(G_{K(E[p])}, E[p])` is injective when some element acts as `−1` (`p` odd); complex conjugation through any embedding `ℚˢ → ℂ` squares to 1, fixes no totally complex field, and is not `±1` on `E[p]` (8 Dec 2026)

- **Status.** Lean, standard axioms or fewer (13 declarations rechecked by the main session;
  `bijective_neg_sub_self` uses `propext`, `Classical.choice`). S79 stage K1, step C, written by lane A to lane E's
  exact statements, which elaborate against these theorems.
  - Files: `TauTrack/LargeImage/{SahRestriction, ComplexConj}.lean`.
  - Main names: `bijective_neg_sub_self`, `explicitRes1_fixingSubgroup_injective_of_smul_eq_neg`,
    **`explicitRes1_fixingSubgroup_injective`**, `explicitRes1_divisionField_injective`,
    `explicitRes1_fixingSubgroup_injective_11a1_three`, `…_seven`; `exists_complexConj_embedding`,
    **`exists_complexConj`**, `complexConj_mul_self`, **`complexConj_not_mem_fixingSubgroup`**,
    `complexConj_apply_eq_inv`, **`complexConj_ne_smul`**.
  - No named inputs. These discharge the hypotheses on `τ` that lane E's Theorem A carries (1.205), and C5's
    injectivity.
- **Statement.**
  - *Restriction.* If `z ∈ G` acts on `M` as `−1` and `p • M = 0` with `p` odd, then `m ↦ z•m − m = −2m` is bijective
    (inverse `((p − 1)/2)•`) and `z` is central modulo the kernel of the action; TauCeti's
    `explicitRes1_injective_of_bijective` then makes restriction to `fixingSubgroup G univ` injective. For `E[p]`
    this is restriction to `G_{K(E[p])}` (TauCeti's `divisionField`). For 11a1 the `−1` comes from 1.206 over
    `K ∋ √−7` at `p = 3` and `K ∋ √−2` at `p = 7`.
  - *Complex conjugation.* An embedding `j : ℚˢ → ℂ` exists; `Complex.conjAe` restricted along `j` to the normal
    extension `ℚˢ/ℚ` is some `τ ∈ G_ℚ` with `j ∘ τ = conj ∘ j`. Then `τ² = 1`; `τ` fixes no totally complex `K`
    (else `j ∘ σ₀` would be a real embedding); `τ` inverts roots of unity, so `ω(τ) = −1`, and 1.203's
    `det_galRep` gives `det ρ̄(τ) = −1 ≠ 1 = det(±1)` for `p` odd.
- **Classical link.** Sah (1968); the embedding `H¹(K, E[p]) ↪ Hom(G_{K(E[p])}, E[p])` in Gross, *Kolyvagin's
  work on modular elliptic curves* (1991) `[memory]`; `det ρ̄(c) = −1` by the Weil pairing.

  Our links reaching classical results: TauCeti's Sah lemma and scalar-trick restriction (used as given), with our
  odd-`p` bijectivity; our `det_galRep` and `sepTorsEquiv` for the determinant of complex conjugation. No novelty
  is claimed.
- **Open.** Nothing from these targets.
- **Could parallel.** Fibre: any central element acting by a scalar `a` with `a − 1` invertible kills `H¹` of the
  quotient; the same lemma serves every Euler-system argument where the image contains a nontrivial homothety.

### 1.208 Kohnen–Zagier at `D = −4` for `ΔE₆` in Lean with no hypothesis: `c_h(4)²/⟨h, h⟩ = 8!/π⁹ · 2¹⁷ · L(ΔE₆ ⊗ χ₋₄, 9)/⟨ΔE₆, ΔE₆⟩`, by pairing the Shintani adjoint with the Jacobi Poincaré series `P₄` (8 Dec 2026)

- **Status.** Lean, standard axioms or fewer (139 declarations rechecked by the main session; `mk0`,
  `mk0_injective` use none, `mem_range_mk0` only `propext`).
  - Files: `TauTrack/ShimuraKohnen/{PoincareTheta, PoincarePairing, AdjointDecay, PoincareAdjoint}.lean`.
  - Main names: `fib_theta_pair`, `hasSum_pj_components`, `PlusLaws`, `PlusPair`, `integral_strip_uF_eq_fdo`,
    `integral_fdo_uW`, **`plusInner_pjPlus`**, **`pjPlus_eq_betaJ`**, `betaJ_neg`, `kerZero`,
    `integral_Ioo_cuspForm_eq_zero`, **`exists_norm_adjMu_le_exp`**, `adjC`, `plusLaws_adjC`, `continuous_adjC`,
    `adjPair`, `integral_fdo_uW_adj`, **`kohnenZagierMinusFour`**.
  - No named inputs. The statement `KohnenZagierMinusFour` (1.183, `PeterssonNorms`) was fixed before any proof and
    checked numerically to `10⁻¹⁴` then; both norms are TauCeti-compatible Petersson products (`petOne` is TauCeti's
    level-one pairing; `plusPet` is Kohnen–Zagier's `Γ₀(4)` product with their `1/6`), and both are positive
    (`plusPet_hTen_pos`, `petOne_deltaE6_pos`), so the identity is not vacuous. The hypotheses (H) and (D) of 1.187
    are both gone: (D) in 1.195, (H) here.
- **Statement.**
  - *(p5) Theta orthogonality.* The fibre integral of `φψ̄v¹⁰e^{−4πy²/v}` for two index-1 Jacobi forms is
    `v¹⁰/(2√v)·(h₀ḡ₀ + h₁ḡ₁)` in their theta components (the `a`-integral as a sum over `ℤ × ℤ`, the `b`-integral by
    Gaussian tiling). So 1.202's fibre unfolding becomes `Σ_γ (Im γτ)^{19/2}/2·e(γτ)Ȳ₀(γτ)` for any pair `(Y₀, Y₁)`
    with the plus laws.
  - *The `SL₂` unfolding.* For any `PlusPair` (the `S`, `T` laws of `(h₀, h₁)`, `Y₀` continuous,
    `(|Y₀|² + |Y₁|²)v^{19/2}` bounded) whose `Y₀` has `e(τ)`-coefficient `c`:
    `∫_𝒟 (v^{19/2}/2)(P₀Ȳ₀ + P₁Ȳ₁) = κ_J c̄`, `κ_J = Γ(17/2)/(4π)^{17/2}`. For plus forms,
    `⟨P₄, H⟩ = 2·4^{−19/2}κ_J·c̄_H(4)`, and so `P₄ = βh` with `β = −4κ_J/(4^{19/2}⟨h, h⟩) < 0` (from
    `c_h(4) = −2`).
  - *Cusp decay of the adjoint.* The kernel terms from the forms with `a = b = 0` depend only on `y`; above height 1
    the domain is the half-strip `|x| < ½`, where `∫ f(x + iy) dx = 0` for a cusp form `f` (the constant
    `q`-coefficient vanishes). The other terms decay. Hence `|(Φ*f)_μ(τ)| ≤ D√v·e^{−π(v−1)/8}` for `v ≥ 1`, every
    level-one cusp form `f` and every `λ ≥ 1`.
  - *The closing step.* `Φ*(ΔE₆)` on `ℂ` (`adjC`) is integrable, satisfies the plus laws (the kernel's `S`, `T` laws
    under the integral), is continuous, and has `(|A₀|² + |A₁|²)v^{19/2} = O(1)`; so it is a `PlusPair`, and its
    `e(τ)`-coefficient is 1.195's `b = 2⁹·8!/π⁹·L(ΔE₆ ⊗ χ₋₄, 9)`. Then `lift_adjoint` with `Φh = −4096ΔE₆`,
    `P₄ = βh`, the pairing of `P₄` with `A` and the value of `β` give `kohnenZagierMinusFour`.
- **Not in Lean.** Other discriminants `D < 0` and the general weight; `λ = 11` (1.183's isomorphism); the holomorphy
  of `Φ*f` itself (not needed).
- **Classical link.** Kohnen and Zagier, *Values of L-series of modular forms at the center of the critical strip*,
  Invent. Math. 64 (1981), Thm. 1 `[memory]`; Kohnen (1985); Shintani (1975); Eichler–Zagier (1985) §5 for Jacobi
  Poincaré series `[memory]`. Waldspurger's theorem is the general form.

  Our links reaching classical results: the Shintani adjoint is paired with the Poincaré series `P₄`, which spans
  `S⁺_{19/2}`, so the adjoint's holomorphy is never proved; only its laws, continuity, growth and one Fourier
  coefficient enter. Lane B judges this close to Kohnen–Zagier's own unfolding. Other links: the corpus's
  `toPlusCuspForm` and Kohnen's isomorphism at `λ = 9`; 1.195's ray integral made constant by the identity
  theorem; Mathlib's `qExpansion_coeff_eq_intervalIntegral` for the vanishing constant term. No novelty is claimed.

  Absence check, 8 Dec 2026: `grep -rniE "kohnen|waldspurger"` over TauCeti (pin `0ebf08e`, `.lake/packages`)
  finds only citations of Kohnen–Zagier's *Modular forms with rational periods* and of Gross–Kohnen–Zagier;
  `grep -rliE "kohnen.?zagier|waldspurger"` over Mathlib finds none; `git grep` of morley-smith-formal
  `origin/main` finds our own Kohnen plus-space files only; `gh search code` for `KohnenZagier`, `Kohnen–Zagier`
  and `Waldspurger` finds PaperLib's Kohnen–Ono indivisibility, its Eichler–Zagier Jacobi notes and a local
  Waldspurger–Tunnell toric functional, and no central-value formula.
- **Open.** Kohnen–Zagier for other `D < 0` (the same chain with `P_{|D|}` and the twisted kernel), and `λ = 11`.
- **Could parallel.** Fibre: to identify an adjoint with a known form, pair it with a Poincaré series that spans the
  space, and only the Fourier coefficient it reproduces is needed. The same move applies to the Saito–Kurokawa lift
  (the Maass lift of S66) and to the Shimura lift for other `D`.

### 1.209 The class group acting on optimal embeddings, generic in the order: Lemma L, the action `[𝔞]φ = αφα⁻¹` for a class-number-one order, freeness from the centraliser; definite quaternions with a Euclidean norm have class number one, and the Hurwitz order does (8 Dec 2026)

- **Status.** Lean, standard axioms. S73 route B, steps B2–B4 (S73-PLAN §23.3). Commits `b4905a7`, `083a469`,
  `6a8bf98`, `115cbcf`; docs `3b105d5` (its message says 1.208–1.209; the numbers are 1.209–1.210).
  - Files: `TauTrack/S73/{OptimalEmbeddingsPic, QuaternionOrders, HurwitzClassOne}.lean`.
    `OptimalEmbeddingsPic` is the generic file, imported read-only by lane D and S79 H2; S73 is its single writer.
  - Main names: **`mem_om_mul_imU`** (Lemma L), `isOptimal_conj`, `Acts.exists`, `Acts.unique`, `Acts.conj_left`,
    `Acts.spanUnit_mul`, `Acts.mul`, `Acts.principal_of_conj`, **`picMulAction`**, **`smul_mk_eq_self_iff`**,
    **`exists_reduce`**; `classNumberOne_of_euclid`, **`centraliser_of_sq`**, **`exists_intertwiner`**; `euclid`,
    **`HurwitzClassOne.classNumberOne`**.
  - Named inputs, each a hypothesis of the generic statements and each witnessed:
    - `ClassNumberOne 𝒪` (as a `Fact`), witnessed for Hurwitz by `classNumberOne`. Since `a5a52a7` the action
      needs only `PrincipalImages R K 𝒪`: every `𝒪φ(𝔞)` is `𝒪α`. Class number one supplies it as an instance, and
      unlike class number one it also holds for Eichler orders in `M₂(ℚ)` (S73-PLAN §23.4).
    - The centraliser condition in `smul_mk_eq_self_iff`, witnessed for `ℚ(√D) → ℍ` by `centraliser_of_sq`
      (1.210, `centraliser_quadratic`).
- **Statement.**
  - *Setting.* `B` is a ring, `𝒪 ⊂ B` a `ℤ`-order, `R` a domain with fraction field `K`. `φ : K → B` is optimal
    when `φ⁻¹(𝒪) = R`.
  - *Lemma L.* For invertible `𝔞`, `𝒪φ(𝔞) ∩ φ(K) = φ(𝔞)`.
  - *The action.* If every left `𝒪`-ideal with bounded denominators is `𝒪α`, then `𝒪φ(𝔞) = 𝒪α` and
    `[𝔞]φ = αφα⁻¹` is optimal and well defined up to `𝒪ˣ`. Principal ideals act trivially and the action is
    multiplicative, so `(FractionalIdeal R⁰ K)ˣ` acts on `Emb/𝒪ˣ` through `Pic(R)`.
  - *Freeness.* If the centraliser of `φ(K)` is `φ(K)`, then `[𝔞]` fixes the class of `φ` only when `𝔞` is
    principal.
  - *Reduction.* If `ψ = εφε⁻¹` with `ε ∈ 𝒪`, then `ψ = [𝔞](γφγ⁻¹)`, with `γ⁻¹ ∈ 𝒪` and `𝒪γ ∩ φ(K) = φ(R)`.
  - *Definite quaternions* `ℍ[ℚ, c₁, 0, c₃]`, `c₁, c₃ < 0`:
    - a Euclidean order with integral norms has class number one (an ideal is generated by an element of least
      norm);
    - the centraliser of `t` with `t² = d < 0` is `ℚ + ℚt`;
    - two elements of the same negative square are conjugate, by `ρ = −d − yx`.
  - *Hurwitz.* Rounding coordinates gives `nrd(q − h) < 1`, with the half-integral points closing the boundary case.
- **Classical link.**
  - Eichler (1955): optimal embeddings and the class group action; see Voight, *Quaternion Algebras*, ch. 30
    `[memory]`.
  - Hurwitz (1896): the Hurwitz order is Euclidean.
  - Skolem–Noether, here in its elementary quaternion form.

  Our links reaching classical results: the generic action is our own construction, with no localisation, only the
  ideal arithmetic of `R` and a principal `𝒪`. Tau Ceti's `PicAction` (on CM homothety classes in `ℂ`) is its
  complex-lattice analogue. No novelty is claimed.
- **Open.** None in these files. B0, B6–B8 remain (S73-PLAN §23.2).
- **Could parallel.** Fibre: one ideal `𝒪φ(𝔞)` carries the whole action. Class number one turns it into one
  quaternion `α`, and `[𝔞]φ` is conjugation by `α`. The same mechanism, with `ℂ` in place of `B`, is the CM action
  on lattices; Heegner points (S79 H2) and Gross's points (lane D) are the two places it is used.

### 1.210 Eichler's count at `2` for the Hurwitz order: `Pic(O_D)` has `1 − (D/2)` orbits on optimal embeddings `O_D → 𝒪` modulo `𝒪ˣ`, for `D < 0` fundamental, by an index computation and the orientation modulo `π = 1 + i` (8 Dec 2026)

- **Status.** Lean, standard axioms. S73 route B, step B5 (S73-PLAN §23.3). Commits `3b824e2`, `91e7f70`,
  `044d53e`, `150f172`.
  - Files: `TauTrack/S73/{HurwitzOrbits, HurwitzOrbitsQuadratic}.lean`.
  - Main names, generic in `R`: **`relIndex_om_mul_span`**, **`nrd_inv_eq_one_or_two`**, **`orbit_cover`**,
    `SameOrient`, `sameOrient_of_acts`, **`smul_ne_piConj`**, **`exists_smul_eq_piConj`**, `not_mem_hurwitz_of_split`,
    **`isEmpty_emb_of_split`**, `card_orbits_eq_two`, `card_orbits_eq_one`.
  - Main names for Tau Ceti's `O_D`: `rankTwo`, `exists_intertwiner_quadratic`, `centraliser_quadratic`,
    `smul_mk_eq_self_iff_quadratic`, `isDedekindDomain`, `isEmpty_emb_split`, `card_orbits_inert`,
    `card_orbits_ramified`, **`card_orbits`**.
  - Named inputs: the generic statements carry `RankTwo R K` (`[R : mR] = m²`), an intertwiner, and an element
    of odd trace or of norm `≡ 2 (mod 4)`. All are witnessed for `O_D`, and the `O_D` statements have only
    `D < 0`, `D` fundamental, and one optimal embedding `φ`.
- **Statement.**
  - *Index.* `[𝒪 : 𝒪y] = nrd(y)²` for `y ∈ 𝒪`, since `det(x ↦ xy) = nrd(y)²`.
  - *The char-2 bound.* For the `γ` of 1.209's reduction, let `m = nrd(γ⁻¹)` and `L = m·𝒪γ = 𝒪γ̄⁻¹`. Then
    `[𝒪 : L] = m² = [φ(R) : φ(R) ∩ L]`, so `𝒪 = φ(R) + L`, and `𝒪 → R/mR` is a ring map to a commutative ring.
    From `ij = −ji` and `(ij)² = −1` one gets `2 ∈ L`, so `m ∈ {1, 2}`.
  - *Cover.* Every class is `[𝔞]φ` or `[𝔞](π⁻¹φπ)`.
  - *Orientation.* `φ ≡ ψ (mod π𝒪)` on `R` is invariant under `𝒪ˣ` (commutators lie in `π𝒪`, `𝒪/π𝒪 = 𝔽₄`) and
    under `[𝔞]`. It separates `φ` from `π⁻¹φπ` when some `x ∈ R` has odd trace, since `nrd(x − π⁻¹xπ)` is then odd.
  - *Ramified.* If some `x ∈ R` has norm `≡ 2 (mod 4)`, then `𝒪φ(𝔭) = 𝒪π` for `𝔭 = φ⁻¹(𝒪π)`, and
    `[𝔭]φ = πφπ⁻¹ = i(π⁻¹φπ)i⁻¹`, from `π² = 2i`.
  - *Split.* An element of `𝒪` of odd trace and even norm would lie in `π𝒪` together with `x − 1`, so there are no
    embeddings.
  - *For `O_D`, `D < 0` fundamental.* No embeddings when `D ≡ 1 (mod 8)`; two orbits when `D ≡ 5 (mod 8)`
    (`ω = (D + √D)/2` has odd trace); one orbit when `D = 4d` (`√d` or `1 + √d` has norm `≡ 2 (mod 4)` as
    `d ≡ 2, 3 (mod 4)`). In one formula: `#orbits = 1 − χ₈(D)`, with `χ₈(D) = (D/2)`.
- **Classical link.** Eichler's local embedding numbers (Eichler 1955; Vignéras, *Arithmétique des algèbres de
  quaternions*, 1980, Ch. III §5 `[memory]`): at a prime `p` ramified in `B`, the maximal order admits `1 − (D/p)`
  local optimal embeddings modulo units. Here `p = 2` and `B = (−1, −1)_ℚ`.

  Our links reaching it: the count is proved globally, with no completion. The inputs are class number one
  (1.209), the index formula from a determinant, and computations modulo `L` and modulo `π𝒪`. Tau Ceti supplies
  `O_D`, its basis, and the integral-closure criterion. No novelty is claimed.
- **Open.**
  - B0: existence of one embedding (Legendre's three squares, by Ankeny 1957).
  - B6: the stabiliser `φ(O_D^×)` and `|𝒪ˣ| = 24`.
  - B7: `|Pic(O_D)| = h(D)` (Tau Ceti's `posDefProperClassEquivPic`).
  - B8: assembly into `r₃(n) = 12(1 − (D/2))H(|D|)`, removing the named input of `gauss_of_squarefree` (1.197,
    S73-PLAN §22).
- **Could parallel.** Fibre: the orientation `R/2R → 𝒪/π𝒪 = 𝔽₄` is the whole difference between the orbits. When
  `2` is inert it is an isomorphism `𝔽₄ ≅ 𝔽₄`, with two choices swapped by Frobenius, which is conjugation by
  `π`. When `2` ramifies, `π` itself comes from an ideal of `R`. The same mechanism at any prime `p` ramified in a
  definite algebra of class number one gives Eichler's `1 − (D/p)`.

### 1.211 The Heegner points of discriminants `−7` and `−4` on `X₀(37)` exactly: `τ_Q = (−17 + √−7)/74` goes to the generator `P = (0, 0)` of 37a1, and at `e₂ = (−6 + i)/37`, a zero of `φ`, `(x, y) → (1, −1) = −2P` (8 Dec 2026)

- **Status.** Lean, standard axioms or fewer (318 declarations rechecked by the main session; the finite tables use
  none or `propext`, `Classical.choice`). S79 stage H1 at 37 (lane D).
  - Files: `TauTrack/Heegner/{Level37Tables, Level37Forms, Level37Identities, Level37}.lean`; `Heegner/CMPoints`
    and `Level11` imported read-only.
  - Main names: `etaSq_tauQ37`, `E₄_tauQ37`, `sig37_tauQ37`, `heegner_algebra37`, `phiF_tauQ37_ne_zero`,
    **`XY_tauQ37`**, **`XY_root_formQ37`**, `phiF_e2`, `etaSq_e2`, `sig37_e2`, `eventually_phiF_ne_zero`, `relations`,
    `subres`, `tendsto_X37`, **`tendsto_XY37_e2`**, `tendsto_XY37_root_formE2`, `E₄_tau0_ne_zero`.
  - No named inputs. The coordinates are those of 1.184's parametrization (`BSDLadder/X0ThirtySevenCurve`:
    `x = g₄/φ²`, `y = h/φ⁴ − 1/2`, `φ = θ_C − θ_D = 2f`).
- **Statement.**
  - *`D = −7`.* `τ_Q = (−17 + √−7)/74` is the root of the Heegner form `[37, 17, 2]`. `φ(τ_Q) ≠ 0` and
    `x(τ_Q) = y(τ_Q) = 0`: the Heegner point of `ℚ(√−7)` is the generator `P`.
  - *`D = −4`.* `e₂ = (−6 + i)/37`, the root of `[37, 12, 1]`, is fixed by `(−6 −1; 37 6) ∈ Γ₀(37)`, so `φ(e₂) = 0`;
    as `τ → e₂`, `(x, y) → (1, −1) = −2P`.
  - *Method* (lane E's two-law method of 1.196). `η²` multipliers give `t = (η(z)/η(37z))²` at the CM points:
    `t(τ_Q) = 3 − 2√−7`, `t(e₂) = 1 − 6i`, both of norm 37, so `σ = t + 37/t` is 6 and 2; `E₄` has the automorphy
    factor `(2√−7 − 3)⁴`. Four Sturm identities: `σ = 6 − 5x − y`, `E₄ ± 37²E₄(37·)` and `(θ_A − θ_B)/φ` in `x`, `y`.
    At `D = −7` an elimination leaves `x(x² − 25x + 4) = 0` against a coprime polynomial, so `x = 0`. Since `φ` has
    zeros, they are shown isolated, and a subresultant `s₁₁x + s₁₀ = 0` (valid where `φ ≠ 0`) gives `x → −s₁₀/s₁₁`
    wherever `s₁₁ ≠ 0`; this proves `φ(τ_Q) ≠ 0` (through `E₄((1 + √−7)/2) ≠ 0`) and the limit at `e₂`.
- **Not in Lean.** The witness script; `L(E^D, 1) ≠ 0` for `D = −7, −4` by exact modular symbols; G0(b) route 2;
  the identification of the limit at `e₂` with the value of the parametrization map `X₀(37) → E` at the elliptic
  point (the map itself is not in Lean, only its coordinates on `ℍ`).
- **Classical link.** Heegner (1952), Birch (1975), Gross–Zagier (1986) §I.1 `[memory]`; for 37a1 the Heegner point
  of `ℚ(√−7)` is a generator up to sign and torsion (Gross–Zagier's examples `[memory]`); S48's numerical table
  (`heegner_37a.py`, normalised by `b(3) = 1`) agrees up to the orientation of the parametrization.

  Our links reaching classical results: 1.184's theta-series parametrization of 37a1; 1.196's two-law method;
  Sturm's bound for the identities; exact elimination in place of numerical enclosure. No novelty is claimed.
- **Open.** As above; then G1–G3.
- **Could parallel.** Fibre: a CM point fixed by an element of `Γ₀(N)` is a zero of every odd form for that element,
  and the limit of `x` there is read off a subresultant; the same handles every Heegner point at an elliptic point.

### 1.212 The char-2 lemma: a ring map from the Hurwitz order to a commutative ring kills `2`, and with the index formula it bounds the reduction of an intertwiner to `nrd ∈ {1, 2}` (8 Dec 2026)

- **Status.** Lean, standard axioms (`two_mul_map_mul_self_eq_zero` uses `propext` only). S73 route B, B5
  step 5 (S73-PLAN §23.2, §23.4). Commits `91e7f70` (inside `nrd_inv_eq_one_or_two`) and `75f41cb` (standalone).
  - File: `TauTrack/S73/HurwitzOrbits.lean`.
  - Main names: `two_mul_map_mul_self_eq_zero`, **`two_eq_zero_of_ringHom`**, **`nrd_inv_eq_one_or_two`**.
  - No named inputs in the char-2 lemma. `nrd_inv_eq_one_or_two` carries `RankTwo R K`, witnessed for `O_D` by
    `HurwitzOrbitsQuadratic.rankTwo` (1.210).
- **Statement.**
  - *Generic.* If `ij = −ji` in a ring `A`, then for every ring map `f : A → C` with `C` commutative,
    `f(i)f(j) = f(j)f(i) = −f(i)f(j)`, so `2·f((ij)²) = 0`. In `ℍ[ℚ, c₁, 0, c₃]`, `(ij)² = −c₁c₃`, so `f` kills
    `2c₁c₃` on any order containing `i` and `j`.
  - *Hurwitz.* `(ij)² = k² = −1`, so every ring map from `𝒪` to a commutative ring kills `2`.
  - *Use.* For the `γ` of the reduction, `L = nrd(γ⁻¹)·𝒪γ` has `[𝒪 : L] = [φ(R) : φ(R) ∩ L]` by the index formula,
    so `𝒪 → 𝒪/L ≅ R/mR` is a ring map onto a commutative ring. Hence `2 ∈ L`, and `m = nrd(γ⁻¹)` divides `2`.
- **Classical link.**
  - The maximal order `𝒪₂` of the ramified quaternion algebra over `ℚ₂` has a unique maximal two-sided ideal
    `P = π𝒪₂`, with `𝒪₂/P ≅ 𝔽₄`. The commutator ideal of `𝒪₂` is `P`, so every commutative quotient factors
    through `𝔽₄` (Vignéras 1980, Ch. II §1; Voight, *Quaternion Algebras*, ch. 13 `[memory]`).
  - From this, Eichler's local orientation count at `2`: `1 − (D/2)` optimal embeddings of `O_{D,2}` into `𝒪₂`
    modulo `𝒪₂ˣ` (Eichler 1955; Vignéras Ch. II §3, Ch. III §5 `[memory]`).

  Our links reaching it: the lemma is used globally, on the Hurwitz order, with `ij = −ji` in place of the
  local structure theory. The index formula `[𝒪 : 𝒪y] = nrd(y)²` (1.210) replaces the completion. No novelty is
  claimed.
- **Open.** The analogue at an odd ramified prime `p`. It needs a pair `i, j` with `p ∣ c₁c₃` in the order, and
  the index formula for that order.
- **Could parallel.** Fibre: noncommutativity measured by a ring map's kernel. An anticommuting pair forces
  `2(ij)²` into the kernel of every commutative quotient. The same one-line argument bounds the quotients of
  any quaternion order by its discriminant, which is how the ramified primes show up in elementary terms.

### 1.213 Hecke's characters from ideal data as TauCeti Grössencharaktere: the descent to the idele class group, the infinity type, the shift, local components at the primes of the modulus on global elements, and the primitive weight; calibrated on `ψ_i` of `ℚ(i)`; S62's `ψ` is the idelic `ψ_i²` (8 Dec 2026)

- **Status.** Lean, standard axioms (138 declarations rechecked by the main session).
  - Files: `TauTrack/Grossen/{IdealData, OfIdealData, LocalGlobal, OfIntegral, GaussianPsi, GaussianPsiSq}.lean`.
  - Main names: `IdealData`, `archChar`, `archValue`, **`IdealData.toHeckeCharacter`**,
    `toHeckeCharacter_mk_of_mem`, `infinityType_toHeckeCharacter`, `shift_toHeckeCharacter`,
    `unitaryPart_ofAdicCompletion`, **`IdealData.toGrossencharacter`**, `conductorExponent_le`,
    **`finiteComponent_algebraMap`**, **`conductorExponent_ne_zero_of_algebraMap`**,
    **`IdealData.unitaryIdealWeight_eq`**, `extendIntegral`, **`IdealData.ofIntegral`**, `IdealData.mul`,
    `IsPureType.add`; `modulusI`, `primaryGen`, `psiData`, **`psiI`**, `unitaryIdealWeight_psiData`; `sigmaI`,
    `psiIdeal_eq_sq`, **`psiSqData_weight`**, **`psiSq`**, **`unitaryIdealWeight_psiSq_apply`**.
  - No named inputs.
- **Statement.**
  - *The descent.* For a number field `K`, a modulus `𝔪`, a character `Ψ` of the fractional ideals prime to `𝔪`
    and an infinity type `n` with `Ψ((β))·∏_w σ_w(β)^{n σ_w} conj(σ_w β)^{n σ̄_w} = 1` for `β ≡ 1 mod^× 𝔪`
    (`IdealData`), the character `x ↦ Ψ(ideal of x_f)·archChar n x` on the ideles congruent to one extends to all
    ideles by weak approximation, is trivial on `Kˣ` and continuous: a TauCeti `HeckeCharacter K`.
  - *Its invariants* (`K` totally complex). The infinity type is `n`; if `n σ + n σ̄ = k` for all `σ`, the shift is
    `k/2`; at `v ∤ 𝔪` the unitary part takes `Ψ(v)N(v)^{k/2}` on a uniformizer. So `IdealData.toGrossencharacter`
    is a `Grossencharacter K 𝔪` with ideal weight `ΨN^{k/2}`.
  - *Primes of the modulus.* For `γ ∈ Kˣ` a unit at `v ∣ 𝔪` and `≡ 1` at the other primes of `𝔪`,
    `χ_v(γ) = (Ψ((γ))·archValue n γ)⁻¹`; one `γ` with this `≠ 1` makes `χ` ramified at `v`. When `χ` is ramified at
    every prime of `𝔪`, TauCeti's primitive weight (the coefficients of S75's `L(s, χ_u)`) is `ΨN^{k/2}`.
  - *Integral data.* `IdealData.ofIntegral` builds the data from a character on integral ideals prime to `𝔪` and
    the check `Ψ((a)) = ∏_σ σ(a)^{−n σ}` on integral `a ≡ 1 mod 𝔪`; `IdealData.mul` multiplies characters.
  - *Calibration.* Over `ℚ(i)`, `ψ_i((π)) = σ(π)` on primary generators `π ≡ 1 mod (1 + i)³` is a
    `Grossencharacter` of modulus `(1 + i)³` (`psiI`), ramified at `1 + i` (seen on the unit `i`), with primitive
    weight `σ(π_𝔞)N(𝔞)^{−1/2}`. Its square for `σ_i(i) = √−1` has ideal weight S62's `psiIdeal`
    (`ψ(π) = λ(π)π² = σ_i(π)²`), and `unitaryIdealWeight_psiSq_apply`: the primitive weight of `psiSq` is
    `𝔞 ↦ ψ(𝔞)N(𝔞)^{−1}` for every ideal `𝔞`. This closes S62's open item "`ψ` as an idelic Hecke character"
    (`S62/IdealSum.lean`, status of 29 Nov 2026).
- **Not in Lean.** The `Ψ₀²` instance over `ℚ(ζ₁₂)` at `(6)` and its conductor (M2, M3 of `docs/CS-PSISQ-FE.md`);
  S75's functional equation applied to `psiSq` (the functional equation of `L(η(4z)⁶, s)` by this route); a converse
  (every Grössencharakter of modulus `𝔪` comes from ideal data).
- **Classical link.** Hecke, Math. Z. 6 (1920), §1, characters on ideals with an infinity type; Chevalley's ideles and
  Tate's thesis (1950), §3; Neukirch, *Algebraic Number Theory*, VII.6, (6.11)–(6.12), the correspondence used here;
  Deuring (1953) for `L(E_i, s) = L(ψ_i, s)`. Our link that reaches it: S41's `HeckeCharacterPID` on generators and
  S62's ideal sums now feed TauCeti's idelic `L`-function machinery through one constructor.
- **Open.** M2–M4 of `docs/CS-PSISQ-FE.md`: `Ψ₀²` over `Kz` at `(6)` via `ofIntegral`, its conductor exactly `(6)`,
  the functional equation of `L(f₁₆ ⊗ f₂₇)` from S75's `heckeXi`, the sign of `W`.
- **Could parallel.** `ψ_ρ` of `ℚ(√−3)` (27a, `η(3z)²η(9z)²Θ_{A₂}(3z)`) and the characters of `ℚ(ζ₁₂)` (S71) by the
  same `ofIntegral` route; Gross's Hecke character for lane D's Heegner work; the CM newforms of conductors 27, 32, 36,
  64 through one functional equation each.

### 1.214 Jacobi Poincaré series `P_{(n,r)}` for every discriminant `N = 4n − r² ≥ 3`, `⟨P_N, H⟩ = 2·4^{−19/2}κ_N c̄_H(N)` on Kohnen's plus space of weight `19/2`, and `P_N = β_N h` with `β_N = 0 ⟺ c_h(N) = 0` (8 Dec 2026)

- **Status.** Lean, standard axioms (95 declarations rechecked by the main session).
  - Files: `TauTrack/ShimuraKohnen/{PoincareSeed, PoincareSeedN, PoincarePairingN}.lean`.
  - Main names: `JSeed`, `pjJacobiG`, `pjPlusG`, `hasSum_fib_pjFunG`, `coefJ_pjFun_eq_zeroG`; `seedN`,
    `hasSum_seedTermN`, `thZ_eq_emod`, `norm_seedN_le`, `seedJ`, **`pjPlusN`**, `hasSum_pjN_components`;
    `eN_mul_conj_add_one`, `exists_norm_uFN_le`, `integral_strip_uFN_eq_fdo`, **`integral_fdo_uWN`**, `kappaN`,
    `kappaN_four`, `integral_compY_fourier`, **`plusInner_pjPlusN`**, **`pjPlusN_eq_smul`**,
    **`pjPlusN_beta_eq_zero_iff`**.
  - No named inputs. `integral_fdo_uWN` takes continuity of `Y_μ` and its Fourier coefficient at `N` as
    hypotheses; `integral_compY_fourier` discharges both for every plus cusp form, and `plusInner_pjPlusN` has none.
- **Statement.**
  - *Seeds.* 1.202's Jacobi Poincaré series is rebuilt for any seed `f` with the two lattice laws and
    `|f| ≤ e^{2πy²/v}e^{−πv}(1 + 2/(πv))` (`JSeed`): convergence, holomorphy, both Jacobi laws, the cusp
    condition, the plus form in `S⁺_{19/2}` and the fibre unfolding, with the same proofs.
  - *The seed at `(n, r)`.* `Σ_t e((n + rt + t²)τ + (r + 2t)z) = e(Nτ/4)θ_{1,r}`, `θ_{1,r}` depends only on
    `r mod 2`, and for `N ≥ 3` completing the square gives the seed bound. Its plus form `P_N` has the seed `e(Nτ/4)`
    in the component `μ ≡ r (mod 2)` and `0` in the other.
  - *The pairing.* `e(Nτ/4)Ȳ_μ` has period 1 (`e(N/4) = e(−r²/4)` against the `T`-law of `Y_μ`); unfolding to the
    strip and `∫₀^∞ v^{17/2}e^{−πNv}dv` give `⟨P_N, H⟩ = 2·4^{−19/2}κ_N c̄_H(N)`,
    `κ_N = Γ(17/2)/(πN)^{17/2}`, for every `H ∈ S⁺_{19/2}`. Since `S⁺_{19/2} = ℂh`, `P_N = β_N h` with
    `β_N⟨h, h⟩ = 2·4^{−19/2}κ_N c̄_h(N)`, and `β_N = 0` exactly when `c_h(N) = 0`. At `N = 4` this is 1.208's
    `plusInner_pjPlus` (`kappaN_four`).
- **Not in Lean.** Kohnen–Zagier for `D ≠ −4`: the twist datum and the `S`-law of the `χ_D`-twisted kernel
  (`docs/CS-KZ-GENERAL-D.md`). Nothing is lost at `N = 1, 2`: `4n − r² ≡ 0, 3 (mod 4)`, so `N ≥ 3` is every
  positive discriminant.
- **Classical link.** Petersson (1932): the Poincaré series represents the coefficient functional,
  `⟨P_N, g⟩ ∝ Γ(k − 1)(πN)^{1−k}c̄_g(N)`; Kohnen, Math. Ann. 271 (1985), §§1–2, for the plus space; Eichler–Zagier
  (1985), Thm. 2.3, for Jacobi Poincaré series. Our link that reaches it: the plus-space Poincaré series comes from
  the Jacobi side through 1.202's fibre unfolding, uniformly in the seed.
- **Open.** Phase B of `docs/CS-KZ-GENERAL-D.md`: the twist datum at `D = −3` (the `S`-law by a finite identity),
  recovering `D = −4`, then `−7`, `−8`; the all-`D` Weil-representation intertwining after a check-in.
- **Could parallel.** The coefficient functional on `J^cusp_{k,1}` for other `k`, and Hecke equivariance of
  `N ↦ P_N`; the Siegel side (Maass lift of `P_N`, S66's `φ₁₀,₁ ↦ χ₁₀`).

### 1.215 Eichler's formula for the Hurwitz order: `#Emb(O_D, 𝒪) = 12(1 − χ₈(D))H(|D|)` for `D < 0` fundamental, from the orbit count at `2`, orbit–stabiliser, and the class group as the quotient by the stabiliser of the ideal action (8 Dec 2026)

- **Status.** Lean, standard axioms. S73 route B, B6–B7 (S73-PLAN §23.5). Commits `24a28f9` (B6), `557aa21` (B7).
  - Files: `TauTrack/S73/{OptimalEmbeddingsCount, HurwitzCount, HurwitzEichler}.lean`.
  - Main names, generic: `card_mul_eq_of_card_stabilizer`, `card_eq_of_stabilizer_eq`, `unitsMulAction`,
    `embClassEquiv`, `mem_stabilizer_iff_commute`, `stabilizer_eq_principal`, **`card_embClass_eq`**.
  - Main names, Hurwitz: **`card_units`** (`24`), `finite_emb`, `card_stabilizer`, **`card_emb_mul_w`**,
    `card_classGroup`, **`hurwitzClassNumber_of_fundamental`**, `card_embClass`, **`card_emb_eq`**,
    `card_emb_eq_of_split`.
  - Named input: `card_emb_eq` takes one optimal embedding `φ`. For `D ≡ 1 (mod 8)` there is none, and
    `card_emb_eq_of_split` covers that case. For the other `D` existence is B0 (1.216).
- **Statement.**
  - *Generic counting.* For a ring `B`, an order `𝒪` with principal images (1.209) and `R` a domain with fraction
    field `K`: `𝒪ˣ` acts on `Emb(R, 𝒪)` with orbits `Emb/𝒪ˣ`, fixing `φ` exactly on the centraliser of `φ(K)`.
    If that centraliser is `φ(K)` for every `φ`, the stabiliser of every class under the ideal action is the group
    of principal ideals, so `#(Emb/𝒪ˣ) = #(Pic-orbits) · #ClassGroup(R)`.
  - *Hurwitz.* `|𝒪ˣ| = 24`, the stabiliser of `φ` in `𝒪ˣ` is `φ(O_Dˣ)` of order `w = 6, 4, 2`, and
    `#Pic(O_D)` is the number `h(D)` of primitive reduced forms (Tau Ceti). With 1.210:
    `#Emb · w = (1 − χ₈(D)) · h(D) · 24`. For `−n` fundamental, `H(n) = 2h/w`, since the terms `g > 1` of
    `H(n) = Σ_{g² ∣ n} 2h(−n/g²)/w(−n/g²)` have `−n/g²` not a discriminant. So
    `#Emb(O_D, 𝒪) = 12(1 − χ₈(D))H(|D|)`.
- **Classical link.** Eichler's trace formula for optimal embeddings, in the definite case of class number one:
  `Σ_{I} #Emb(O_D, O_r(I))/|O_r(I)ˣ| = h(D) · Π_{p | disc} (1 − (D/p))` (Eichler 1955, *Zur Zahlentheorie der
  Quaternionen-Algebren*; Vignéras 1980, Ch. III Thm 5.11 `[memory]`). With one class and `disc = 2` this is
  `#Emb/24 = h(D)(1 − (D/2))/w`. The Hurwitz case is Venkov's quaternionic route to Gauss (Venkov 1929).

  Our links reaching it: the local factor `1 − (D/2)` comes from the global char-2 lemma and the orientation
  modulo `π` (1.210, 1.212), not from local embedding theory. The class group is reached as the quotient by the
  stabiliser of our generic ideal action, and `h(D)` through Tau Ceti's form–ideal bijection. No novelty is
  claimed.
- **Open.** The pairs `(I, φ)` version for orders of class number `> 1` (lane D at `37`, S73-PLAN §23.4), and the
  odd ramified primes (1.212 Open).
- **Could parallel.** Fibre: orbit–stabiliser twice, once for `𝒪ˣ` (giving `w`) and once for the ideals (giving
  `h`). The `24 = |𝒪ˣ|` and the `w` of `O_D` cancel into the `12` and the `1/w` weights of the Hurwitz class
  number.

### 1.216 Optimal embeddings into the Hurwitz order are integer points, and Gauss's `r₃(n) = 12(H(4n) − 2H(n))` follows from Legendre's existence statement (8 Dec 2026)

- **Status.** Lean, standard axioms. S73 route B, B8 (S73-PLAN §23.5). Commit `d4ab244`.
  - File: `TauTrack/S73/HurwitzGauss.lean`.
  - Main names: `fg_hurwitz`, `isIntegral_of_mem`, `two_root_mul_self`, `embOfRoot`, `embOfRoot_generator`,
    **`isOptimal_of_fundamental`**, `mem_embSet_of_map`, **`card_emb_eq_ncard`**, `r3_eq_of_four_mul`,
    `r3_eq_of_mod_eight_three`, **`gauss_of_legendre`**, `legendre_lt_twelve`.
  - Named input of `gauss_of_legendre`: `hL : ∀ n, Squarefree n → n % 8 ≠ 7 → r₃(n) ≠ 0`. This is Legendre's
    existence statement for squarefree `n`. It is true, free of the count, and witnessed below `12`
    (`legendre_lt_twelve`, `decide +kernel`).
- **Statement.**
  - *Integrality.* `𝒪 = ℤ⟨1, i, j, ζ⟩` is a finite `ℤ`-module, so its elements are integral. For `D`
    fundamental, `O_D` is the integral closure of `ℤ` in `ℚ(√D)`. So every ring map `φ : ℚ(√D) → ℍ` with
    `φ(ω) ∈ 𝒪` is optimal.
  - *Roots.* A root `q` of `X² − DX + (D² − D)/4` has trace `D` and norm `(D² − D)/4`. Then `(2q − D)² = D`,
    and `√D ↦ 2q − D` defines `φ` with `φ(ω) = q`. So `φ ↦ φ(ω)` in coordinates is a bijection from
    `Emb(O_D, 𝒪)` onto B1's integer points (`embSet hurB D`).
  - *Gauss.* For squarefree `n` with `r₃(n) ≠ 0`, 1.215 and B1 give `r₃(n) = 12H(4n)` for `n ≡ 1, 2 (mod 4)`
    (`D = −4n`, `χ₈ = 0`) and `r₃(n) = 24H(n)` for `n ≡ 3 (mod 8)` (`D = −n`, `χ₈ = −1`). S73's reduction then
    gives `r₃(n) = 12(H(4n) − 2H(n))` for every `n`.
- **Classical link.** Gauss's three-squares formula (*Disquisitiones* 1801, art. 291–292): the number of
  primitive representations of `n` by `x² + y² + z²` is `12h(−4n)` or `24h(−n)` according to `n` modulo `8`
  `[memory]`. Legendre (1798) proved the existence half: `n` is a sum of three squares unless `n = 4^a(8b + 7)`.
  The quaternionic proof through embeddings into the Hurwitz order is Venkov's (1929); Eichler (1955) placed it
  in the theory of optimal embeddings.

  Our links reaching it: the route is S73's own, through the generic `Pic` action (1.209), the orbit count at
  `2` (1.210, 1.212), the class-group count (1.215), and the coordinate bijection here. Only Legendre's
  existence remains as an input. No novelty is claimed.
- **Open.** B0, Legendre's existence statement for squarefree `n ≢ 7 (mod 8)`: done in 1.219, by
  Davenport–Cassels with Tau Ceti's Hasse–Minkowski.
- **Could parallel.** Fibre: integer points on a quadric correspond to ring maps. The same bijection works for
  any order that is a finite `ℤ`-module, and the count of points on `X² − DX + (D² − D)/4 = 0` becomes a count of
  embeddings. The Gross lattice and `r_Q(n)` for the ternary form of an order are the same computation.

### 1.217 Kolyvagin's (h5) for 11a1 over `ℚ(√−7)` at `p = 3, 13, 17, 19`: `y_K ∉ pE(K) + E(K)_tors`; `rank E(K) = rank E^{−7}(ℚ) > 0`, `E(K)_tors = ℤ/5`, `E(K)[n] = 0` for `n` prime to 5; `p = 7` over `ℚ(√−2)` for S48's point (8 Dec 2026)

- **Status.** Lean, standard axioms (95 declarations rechecked by the main session).
  - Files: `TauTrack/Index11/{Twist, Rank, Saturation, MorePrimes}.lean`; sheet `docs/CS-K3-INDEX-11.md`.
  - Main names: `twistEquiv`, `map_twistEquiv`, `exists_minus`, `exists_plus`, **`finrank_curveK_eq`**,
    **`finrank_curveK_neg7`**, **`exists_bcK_eq_of_isOfFinAddOrder`**, **`eq_zero_of_nsmul_eq_zero`**,
    `twistEquiv_heegnerPoint_sub`, `torsion_twistModel_neg7_eq_bot`, **`nsmul_ne_some_of_card`**,
    **`heegnerPoint_ne_nsmul_add_of`**, **`heegnerPoint_ne_three_nsmul_add`**, `heegnerPoint_not_mem_three_nsmul`,
    **`heegnerPoint_ne_nsmul_add_13_17_19`**, `heegnerPointNeg8_ne_seven_nsmul_add`.
  - No named inputs. `MorePrimes.lean` peaks at 9.7 GB (the count over `𝔽₁₃₁²`).
- **Statement.**
  - *Twists over a quadratic field.* For `K = ℚ(t)`, `t² = D`, the variable change
    `ψ(x, y) = (4Dx, 4Dt(2y + 1))` is an isomorphism `E(K) ≃ E^D(K)` that anticommutes with `σ`; with Galois descent
    this gives `rank E(K) = rank E(ℚ) + rank E^D(ℚ)`. For 11a1 and `K = ℚ(√−7)`: `rank E(K) = rank E^{−7}(ℚ) > 0`.
  - *Torsion.* Every torsion point of `E(ℚ(√−7))` is rational, so `E(K)_tors = ℤ/5`, and `E(K)[n] = 0` for `n`
    prime to 5 (K1's side condition `E(K)[p] = 0`).
  - *(h5).* For 1.196's Heegner point `y_K = (ω, 4ω − 4)`, `ψ(y_K − σy_K) = (36, −484)` on `E^{−7}`, which is
    torsion-free over `ℚ`. So `y_K ∈ pE(K) + E(K)_tors` would put `(36, −484)` in `pE^{−7}(ℚ)`, and a reduction
    certificate rules that out: if `#E(𝔽_ℓ) = p·m` and `m` does not kill the reduction of the point, it is not in
    `pE(ℚ)`. Certificates at `ℓ = 3, 31, 41, 131` give `p = 3, 13, 17, 19`; at `ℓ = 5`, S48's point
    `(−3 + √−2, 3 + 3√−2)` on 11a1 over `ℚ(√−2)` is not in `7E(K) + E(K)_tors`.
- **Not in Lean.**
  - `rank E(ℚ(√−7)) ≤ 1`: through K1 at `p = 3` (now unblocked) or a 2-descent on `E^{−7}` with `S = {2, 7, 11}`
    (TauCeti's `pow_rank_add_one_le_prod` needs `v(disc) ≤ 1`, which fails at 7 and 11).
  - That S48's `ℚ(√−2)` point is the Heegner point of `τ = (−3 + √−2)/11` (1.196's method).
  - Certificates found but not formalised: `p = 31, 41, 47` (`D = −7`), `p = 13, 23, 29, 31, 37, 47` (`D = −8`).
  - The index for all `p` at once: an explicit constant in `|ĥ − h| ≤ C` (TauCeti has only `∃ C`), a point search
    below a height bound, a certified interval for `ĥ`. Listing in the sheet, §3.
- **Classical link.** Kolyvagin (1990), Gross (1991) `[memory]`: (h5), `p ∤ [E(K) : ℤy_K]`; the twist decomposition
  `E(K) ⊗ ℚ = E(ℚ) ⊗ ℚ ⊕ E^D(ℚ) ⊗ ℚ`. Our links that reach them: 1.196's exact Heegner point, S48's twist point, and
  S51's two-prime torsion certificates feed kernel point counts. Classical facts formalised, not a new route.
- **Open.** Rank ≤ 1 (K1 or 2-descent); the `D = −8` identification; the index for every `p` by heights.
- **Could parallel.** 37a1 over its Heegner fields (lane D's `y_K = P`, 1.211); the same minus-map certificate for
  any `p` and any curve whose twist is torsion-free over `ℚ`.

### 1.218 Kolyvagin's argument, Layer A complete: a Kolyvagin system of depth two over the Kolyvagin places away from a finite set bounds the Selmer group, `Sel = 𝔽_p·κ₁`, for a quadratic `K/k`, odd `p` and surjective `ρ̄_p` (8 Dec 2026)

- **Status.** Lean, standard axioms (67 declarations rechecked by the main session).
  - Files: `TauTrack/Kolyvagin/{UnramifiedEvaluation, LocalFrobenius, GlobalFrobenius, JointImage, KolyvaginPrime,
    FrobeniusValue, ChebotarevField, ChebotarevStep, KolyvaginSystem}.lean` (with 1.205's files).
  - Main names: `eq_zero_of_mem_unramified_of_evalH1_eq_zero`, `exists_mem_torsionKernel_apply_eq`, `frobLift`,
    `localEmb`, `localization`, `inertiaDegree_eq_two`, `torsionRes_galoisConj_frobLift`,
    `exists_mem_torsionKernel_apply_mul_self`, `IsKolyvaginPlace`, `KolyvaginPlace`,
    **`exists_kolyvaginPlace_localization_eq_zero_iff`**, `KolyvaginPlaceAway`, `lagrangianInvolution_at`,
    `IsKolyvaginSystem`, **`kolyvaginArgument_of_isKolyvaginSystem`** (Theorem A),
    **`sel_eq_span_of_isKolyvaginSystem`**.
  - No named inputs. Theorem A carries the system as a hypothesis `IsKolyvaginSystem σ₀ τ B₀ Sel ε κ₁ κ₂ κ₃`,
    as the sheet planned: `ε² = 1`; Sel's local conditions at Kolyvagin places away from `B₀`; `κ₁ ∈ Sel`,
    `κ₁ ≠ 0`; the `τ`-eigenvalues `ε, −ε, ε` of `κ₁, κ_ℓ, κ_{ℓ₁ℓ₂}`; the singular parts (A4); reciprocity
    `recip₂`, `recip₃`. None contains the conclusion; all are Kolyvagin's properties of the Heegner classes
    (Gross §§4–5). A witness is Layer B's output.
- **Statement.** Let `K/k` be quadratic, `σ₀ : K → kˢ`, `W` elliptic over `k`, `p` odd with `ρ̄_p` onto
  `GL(W[p])`, and `τ ∈ G_k` an involution on `W[p]` outside `G_K` that is not `±1` (lane A's complex conjugation,
  1.207). If `B₀` is finite and `(Sel, ε, κ)` is a Kolyvagin system away from `B₀`, then all hypotheses of 1.205's
  `KolyvaginArgument` hold, and `Sel = 𝔽_p·κ₁`. What the theorem proves:
  - `τ` acts as an involution on `H¹(K, E[p])`; localization commutes with the global and local involutions.
  - At every Kolyvagin place, `(H¹(K_λ, E[p]), H¹_ur)` with the local Tate pairing and the involution from a
    Frobenius lift of `k_v` is a Lagrangian involution (`Φ²` is the Frobenius of `K_λ`, inertia degree 2).
  - Chebotarev, both forms: for classes `[z₁], [z₂]` and signs `δᵢ`, infinitely many Kolyvagin places `w` have
    `loc_w[zᵢ] = 0 ⟺ yᵢ + δᵢ·Tyᵢ = 0` (`exists_kolyvaginPlace_localization_eq_zero_iff`), through a finite Galois
    `M/k` cutting out both cocycles and Kolyvagin's choice `σ = τu`, with TauCeti's Chebotarev theorem.
  - `B₀` is needed: a Kolyvagin place asks only that inertia fix `E[p]`, which allows multiplicative reduction with
    `p ∣ ord(Δ)`, where the Kummer image need not be the unramified classes.
- **Not in Lean.** Layer B: the Kolyvagin classes `κ_n` from Heegner points over ring class fields (Kolyvagin's
  derivative, Gross §§3–5), hence a witness of `IsKolyvaginSystem`; `recip₂`, `recip₃` from the global sum formula
  for the true Selmer group; `p` split in `K` (Mazur's lemma, N1).
- **Classical link.** Kolyvagin (1990); Gross, *Kolyvagin's work on modular elliptic curves* (1991), §§6–9: the
  Selmer bound from local Tate duality at the primes above Kolyvagin primes. Our links that reach it: the abstract
  Lagrangian-involution form of the local step (1.205), lane A's large image and complex conjugation (1.203–1.207),
  TauCeti's Chebotarev and decomposition groups.
- **Absence listing (8 Dec 2026, corrected the same day).** TauCeti at pin `0ebf08e`: `grep -ril kolyvagin` lists 16
  files. One has content: `Algebra/MonoidAlgebra/KolyvaginDerivative.lean`, Kolyvagin's derivative and lifted-norm
  operators in `k[G]` with `(σ − 1)D(σ, m) = mσ^m − N(σ, m)` and the product form `(σ_q − 1)D_r = (m_q − N_q)D_{r/q}`
  (used in 1.225). `LinearAlgebra/SelmerData.lean` is Mazur–Rubin's local-condition algebra; the other 14 cite
  Rubin, Mazur–Rubin or Burns–Sakamoto–Sano (cyclotomic Euler system preliminaries, unramified cohomology). The first
  version of this listing said "citations only", which missed the derivative file. Upstream TauCeti has `LinearAlgebra/SelmerData`
  (Mazur–Rubin's local-condition algebra, no Kolyvagin bound). Mathlib: no hit. `morley-smith-formal` origin/main:
  `EulerSystemPieces`, `Curve11ThreeInputs` (earlier corpus inputs, no Selmer bound). `gh search code "Kolyvagin
  language:Lean"`: Alpöge's GRH replay and LeanPool (cyclotomic Kolyvagin derivatives), CBirkbeck/AINTLIB (Thaine),
  facebookresearch/atlas-lean (Kolyvagin's derivative identity, Gross (3.5); Heegner ideals and isogeny; its
  blueprint node "Kolyvagin's theorem modulo p" is "still to be broken down", and `rank_eq_one_of_simple_zero_lSeries`
  is a `theorem_wanted`). No Lean proof of the Selmer bound for elliptic curves was found.
- **Open.** Layer B (sheet §Layer B, (S1)–(S5)); reciprocity from the sum formula; then K1 for 11a1 at `p = 3` over
  `ℚ(√−7)` with lane A's (h5) (1.217).
- **Could parallel.** Mazur–Rubin's Kolyvagin systems of higher depth (TauCeti's `SelmerData` relaxed/strict
  conditions); 37a1 with lane D's Heegner point (1.211); Rubin's cyclotomic Euler system, whose units TauCeti has.

### 1.219 Legendre's existence statement for squarefree `n` by Hasse–Minkowski and a Davenport–Cassels descent, and Gauss's three-squares formula `r₃(n) = 12(H(4n) − 2H(n))` for every `n` with no named inputs (8 Dec 2026)

- **Status.** Lean, standard axioms. S73 route B, B0 (S73-PLAN §23.4 choice, §23.6 sheet, §23.7). Commit `e1feede`.
  - File: `TauTrack/S73/LegendreThreeSquares.lean`.
  - Main names: `exists_round`, `exists_int_of_scaled`, **`exists_int_of_rat`**, `exists_sq_add_eq_zero`,
    `exists_sq_add_sq_eq_neg_one`, `exists_sq_of_mod_eight`, **`exists_padic`**, `represents_atFinitePlace_of`,
    `represents_atRealPlace_of`, `locallyRepresents`, **`exists_rat`**, **`legendre_squarefree`**, **`gauss`**.
  - No named inputs. Tau Ceti's `represents_iff_locallyRepresentsScalar` (Hasse–Minkowski over number fields)
    is used as a theorem; its axioms are standard (checked).
- **Statement.**
  - *Davenport–Cassels for `x² + y² + z²`.* If `Q(z) = nd²` with `z ∈ ℤ³`, round `z = dq + r` with
    `2|rᵢ| ≤ d`. Either `r = 0`, and then `Q(q) = n`, or `e = nd − dQ(q) − 2⟨q, r⟩` satisfies `de = Q(r)`,
    so `0 < e < d`. The point `z' = eq + (Q(q) − n)r` has `Q(z') = ne²`. Descent on `d` turns every rational
    point into an integral one.
  - *Local points.* In `ℤ_p`, `p` odd, `−1 = α² + β²` by Hensel from `𝔽_p`, and then
    `((n − 1)/2·α)² + ((n − 1)/2·β)² + ((n + 1)/2)² = n`. In `ℤ₂`, `u ≡ 1 (mod 8)` is a square by Hensel
    (`‖1 − u‖ ≤ 1/8 < 1/4 = ‖2‖²`), and `n − b² − c² ≡ 1 (mod 8)` for a suitable `(b, c)` whenever
    `n ≡ 1, 2, 3, 5, 6 (mod 8)`. At `ℝ`, `(√n, 0, 0)`.
  - *Global.* Mathlib's `padicEquiv` carries the points to Tau Ceti's completions. Hasse–Minkowski gives a
    rational point, and the descent gives an integral one. So every squarefree `n ≢ 7 (mod 8)` is a sum of
    three squares, and with 1.216, `r₃(n) = 12(H(4n) − 2H(n))` for every `n`.
- **Classical link.**
  - Legendre's three-square theorem (1798), existence half; Gauss (1801, art. 291–292) for the count.
  - The Hasse–Minkowski theorem (Hasse 1923). The Davenport–Cassels lemma (Cassels, *Rational Quadratic
    Forms*, ch. 6; for three squares already Aubry 1912) `[memory]`.
  - Gauss's formula in Zagier's normalisation, through Hurwitz class numbers.

  Our links reaching it: the count comes from S73's route B (1.209, 1.210, 1.212, 1.215, 1.216), through the
  `Pic` action on optimal embeddings into the Hurwitz order and the orbit count at `2`. Existence is the
  local–global principle as Tau Ceti states it, plus the descent. This reaches Gauss's formula for all `n` from
  S73's reduction to squarefree `n` (round 18). No novelty is claimed.
- **Corollaries** (`TauTrack/S73/GaussCorollaries.lean`, standard axioms):
  - **`legendre`**: `r₃(n) ≠ 0 ↔ n ≠ 4^a(8b + 7)`. Legendre's theorem in full: B0's
    `r3_ne_zero_of_mod_eight` needs only `n` modulo `8`, and `r₃(4n) = r₃(n)`.
  - **`eureka`**: every `n` is a sum of three triangular numbers. This is Gauss's diary entry of
    10 July 1796, since `8n + 3` is a sum of three odd squares.
  - **`class_number_relation`**: for `n ≥ 1`,
    `∑_{i + j = n} r₁(i)(H(4j) − 2H(j)) = (2/3)(σ(n) − 4σ(n/4))`. This is Jacobi's four-square
    theorem `θ · θ³ = θ⁴` (`ThetaCube.phi_mul_r3`, S56) with Gauss's formula substituted.
- **Open.** `r_Q(n)` for the ternary forms of other class-number-one orders, by the same route
  (1.216 Could parallel; S73-PLAN §24 option C).
- **Could parallel.** Fibre: a rational point becomes an integral one by reflecting through the nearest lattice
  point. The descent is the Euclidean algorithm for `ℤ³` with the norm `Q`. It works for any positive form with
  covering radius `< 1`; for the Hurwitz order's norm form this is the same rounding as its class number one
  (1.209).

### 1.220 The `χ_D`-twisted generating theta of any twist datum satisfies its `S`-law given one finite identity in the Fourier coefficients of the weights; the identity at `D = −3` by a table in `ℤ[ω]`, so the `S`- and `T`-laws hold there (8 Dec 2026)

- **Status.** Lean, standard axioms or a subset (77 declarations rechecked by the main session).
  - Files: `TauTrack/ShimuraKohnen/{TwistGeneral, TwistMinusThree}.lean`; numerics
    `scripts/numerics/shk_twist_general.py` (floats bounded only).
  - Main names: `sgExp_shiftT`, `row_poissonT`, **`TwistDatum`**, `TwistDatum.what`, `twThetaD`, `bExpC_rescale`,
    `twBsumD`, **`twThetaD_eq`**, **`TwistDatum.SIdentity`**, `twTermD_S`, **`twThetaD_S`**, **`twThetaD_T`**;
    `leg3`, `wM3`, `twistM3`, `om_eq`, `tableF_eq_zero`, **`sIdentity`**, **`twThetaM3_S`**, **`twThetaM3_T`**.
  - No named inputs. `SIdentity` is a hypothesis of `twThetaD_S`; `MinusThree.sIdentity` discharges it at
    `D = −3` (`decide` over 18 residue cases, each for every `ρ mod 6`).
- **Statement.**
  - *Datum.* Integer weights `W_μ(a, b, c)`, `μ ∈ {0, 1}`, `|W| ≤ 1`, period `t` in `c` and `2t` in `b`, supported
    on forms of discriminant `−t(μ + 4m)`. The twisted theta `T_μ(τ, z; s)` is 1.208's Siegel theta at `τ/t`
    weighted by `W_μ`.
  - *Borcherds' form.* Poisson along `c ≡ c₀ (mod t)` and the finite Fourier transform `Ŵ_μ(a, b, d)` turn the
    `b`-sum into the corpus's index-`t` thetas `θ_{t,ρ}(τ, ξ/√t)`, so `T_μ` is a sum over `(a, d) ∈ ℤ²` of
    `e^P·Σ_ρ Ŵ_μ(a, ρ, d)θ_{t,ρ}`.
  - *`S`-law.* If `2√t·Ŵ_μ(−d, ρ, a) = i·Σ_{ν mod 2t} e(ρν/2t)(Ŵ_0 + (1 − 2μ)Ŵ_1)(a, ν, d)` (`SIdentity`), then
    `T_μ(−1/τ, z; s/τ) = |τ|·i(−iτ/2)^{1/2}(T_0 + (1 − 2μ)T_1)(τ, z; s)`, the same law as `TwistPoisson.twTheta_S`
    at `D = −4`; the `T`-law `T_μ(τ + 1) = e(−μ/4)T_μ` follows from the support alone.
  - *`D = −3`.* `W = χ₋₃(Q)` (`(a/3)` if `3 ∤ a`, else `(c/3)`) on forms with `3 ∣ Δ`, `−Δ/3 ≡ μ (mod 4)`; the
    identity reduces to `(2 + 4ω)Ŵ_μ(−d, ρ, a) + Σ_ν e(ρν/6)(…) = 0` in `ℤ[ω]`, checked by the kernel.
- **Not in Lean.** `D = −4` through the datum (to recover `TwistPoisson`), `D = −7, −8`; the datum versions of
  `TwistPoisson`'s parity, Taylor coefficient and `z`-law (three more datum fields); the identity for all
  fundamental `D < 0` (the Weil-representation intertwining).
- **Classical link.** Borcherds, Invent. Math. 132 (1998), Thm 5.2 (theta lifts in Borcherds' form); Bruinier–Ono,
  Adv. Math. 246 (2013), Prop. 3.2 (the genus character intertwines the Weil representation of the rescaled
  lattice with the dual of `⟨2⟩`). Our link that reaches it: the intertwining becomes a finite identity in the
  `Ŵ`, decidable per `D`. Numerics confirm it for `D = −3, −4, −7, −8, −11, −15, −20, −23, −24`.
- **Open.** Recover `D = −4`; `D = −7` in `ℤ[ζ₇]`, `D = −8` in `ℤ[ζ₈]`; then Kohnen–Zagier at `D = −3`; the all-`D`
  identity after a check-in.
- **Could parallel.** Gauss sums: the identity is a twisted Gauss-sum evaluation, so S71's Jacobi and Gauss sums over
  `ℚ(ζ₁₂)` may give it for all `D` at once; Zagier's traces of singular moduli (twisted Borcherds lifts).

### 1.221 Kolyvagin's bound for the true `p`-Selmer group: reciprocity and the local conditions derived, so a Kolyvagin family (the classes' own properties only) gives `Sel_p(E/K) = 𝔽_p·κ₁` (8 Dec 2026)

- **Status.** Lean, standard axioms (18 declarations rechecked by the main session).
  - File: `TauTrack/Kolyvagin/SelmerSystem.lean`.
  - Main names: `selmerSpace`, `IsSelmerAway`, **`sum_localTateWeilPairing_eq_zero_of_isSelmerAway`**,
    `localPairingAt_locAt_eq_zero`, `localPairingAt_locAt_add_eq_zero`,
    **`exists_finite_forall_locAt_mem_unramifiedAt`**, `IsKolyvaginFamily`, `IsKolyvaginFamily.isKolyvaginSystem`,
    `IsKolyvaginFamily.restrict`, **`selmerSpace_eq_span_of_isKolyvaginFamily`** (Theorem B).
  - No named inputs. Theorem B carries `IsKolyvaginFamily` as a hypothesis: `ε² = 1`, `κ₁` a nonzero Selmer class,
    `κ_ℓ` Selmer away from `w`, `κ_{ℓ₁ℓ₂}` Selmer away from `{w₁, w₂}`, the `τ`-eigenvalues, the singular parts
    (A4). None contains the conclusion; all are Gross's Prop. 6.2 and §§4–5 for the derivative classes. A witness is
    Layer B's output.
- **Statement.**
  - *The Selmer group.* `selmerSpace E p` is TauCeti's `selmerGroup`, local conditions at every place of `K`
    (finite and infinite), as an `𝔽_p`-subspace of `H¹(K, E[p])`.
  - *Reciprocity.* If `a, b` satisfy the Selmer conditions away from a finite set `S` of finite places, their local
    Tate pairings over `S` sum to zero: TauCeti's global reciprocity, the other terms killed by Kummer isotropy
    (finite places) and the infinite pairing on the kernel. No assumption on real places, which supersedes the
    all-complex version of 1.205's `Reciprocity.lean`. Hence `recip₂`, `recip₃`.
  - *Local conditions.* For any finite `B₁` there is a finite `B₀ ⊇ B₁` (bad-model places and places above `p`) with
    every Selmer class unramified at every Kolyvagin place over `v ∉ B₀`.
  - *Theorem B.* With 1.218's hypotheses on `K/k`, `p`, `ρ̄_p` and `τ`, a Kolyvagin family away from a finite `B₁`
    gives `Sel_p(E/K) = 𝔽_p·κ₁`.
- **Not in Lean.** Layer B, the derivative classes from Heegner points; `IsSelmerAway` at the places above `N` needs
  `E(K_v)[p] = 0` (Gross's (h3), `p ∤ c_v`), which for 11a1 at `p = 3` is 1.196's `LocalTorsion11`.
- **Classical link.** Gross (1991), §§6–10; Milne, *Arithmetic Duality Theorems*, I §§2–4 (global reciprocity, local
  duality). Our link that reaches it: TauCeti's Selmer group and reciprocity fed into 1.218's Theorem A through
  1.205's abstract Lagrangian form.
- **Open.** Layer B ((S1)–(S5), the derivative classes); then K1 for 11a1 at `p = 3` over `ℚ(√−7)`.
- **Could parallel.** The same reduction for Rubin's cyclotomic Euler system (TauCeti has the units), and for
  Mazur–Rubin systems with relaxed/strict conditions (TauCeti's `SelmerData`).

### 1.222 The twisted Shintani kernel and lift for any Kohnen–Zagier datum: parity, Taylor coefficient, `z`-law and `SL₂(ℤ)`-invariance of the lift from four symmetry fields of the weights; `D = −4` recovered from the general datum, `D = −3` a full datum (8 Dec 2026)

- **Status.** Lean, standard axioms or a subset (77 declarations rechecked by the main session).
  - Files: `TauTrack/ShimuraKohnen/{TwistMinusFour, TwistKernelD, KDatumMinusThree, LiftIntegralD}.lean`.
  - Main names: `twistM4`, **`twThetaD_twistM4`**, `twTheta_S_of_datum`, `twTheta_T_of_datum`, `kdM4`,
    **`twKerD_kdM4`**; **`KDatum`**, `twThetaD_neg_s`, `twKerD_even_eq_zero`, `twKerD_eq_tsum`, `norm_twKerD_le`,
    `twThetaD_smulT`, `twThetaD_smulS`, **`twKerD_S`**, **`twKerD_T`**, `twKerVD_S`, `twKerVD_T`; `wM3_neg`,
    `wM3_formT`, `wM3_formS`, `wM3_zero_sum`, **`kdM3`**; `liftDensity_S`, `integrableOn_liftDensity`,
    **`shkLift_slash_S`**, `shkLift_slash_T`, **`shkLiftSIF`**.
  - No named inputs. `KDatum` extends 1.220's `TwistDatum` by `W(−Q) = −W(Q)`, invariance under the forms' `T` and
    `S`, `Σ_{c mod t} W_μ(0, b, c) = 0`, and the `S`-identity; `kdM3` (`D = −3`, residues by `decide`) and `kdM4`
    (`D = −4`) witness every field.
- **Statement.**
  - *`D = −4` recovered.* Round 4's weights as a datum with `t = 4`; its twisted theta is `TwistPoisson.twTheta`, its
    identity a table in `ℤ[i]`, and the general `S`- and `T`-laws give back round 4's; its kernel is round 4's
    `twKer`.
  - *Generic kernel.* For a `KDatum`, the twisted theta is odd in `s`, the kernel (the `λ`-th Taylor coefficient in
    `s`) vanishes for even `λ`, has a series form and a bound, transforms in `z` under `T` and `S` through the
    forms' symmetries, and satisfies the `τ`-laws `S`, `T` of the plus space.
  - *Generic lift.* The lift density is `T`- and `S`-invariant and integrable on the truncated domain
    (`v₀ = 1/(2t)`); the lift of a plus form `H` is a slash-invariant form of weight `2λ` for `SL₂(ℤ)`.
- **Not in Lean.** The generic unfolding (`LiftUnfoldD`); the `(0, n)`-terms at `D = −3`, where both `h₀` (with
  `θ_{3,0}`) and `h₁` (with `θ_{3,3}`) contribute through `Ŵ₀(0, 0, n) = Ŵ₁(0, 3, n) = i√3·χ₋₃(n)`; the Fourier
  coefficients `c(3j²)`, the `χ₋₃` Shimura match, the adjoint at level 9, Kohnen–Zagier at `D = −3`.
- **Classical link.** Kohnen, Math. Ann. 271 (1985) and Kohnen–Zagier, Invent. Math. 64 (1981): the `D`-th Shintani
  lift with the genus character `χ_D`; Gross–Kohnen–Zagier (1987), §II, for the kernel in theta form. Our link that
  reaches it: the four symmetries of the weights are the whole input, checked per `D` by finite tables.
- **Open.** As in "Not in Lean"; then `D = −7, −8`; the all-`D` identity after a check-in.
- **Could parallel.** The same `KDatum` for the twisted Borcherds lift (Bruinier–Ono), and Zagier's traces of
  singular moduli at `D = −3, −4`.

### 1.223 `Ψ₀²` as a Grössencharakter of `ℚ(ζ₁₂)` with conductor exactly `(6)`, and the functional equation of `L(f₁₆ ⊗ f₂₇, s)`: `Λ(s) = 432^s Γ_ℂ(s)Γ_ℂ(s − 2)L(s)` is entire, `Λ(5 − s) = W·Λ(s)`, `W = ±1`, and `L` continues to `ℂ` (8 Dec 2026)

- **Status.** Lean, standard axioms or a subset (130 declarations rechecked by the main session).
  - Files: `TauTrack/HodgeRho/{PsiSqIdelic, PsiSqConductor, RankinPsiSqFE}.lean`; addition to
    `TauTrack/Grossen/LocalGlobal.lean` (`IdealData.lt_conductorExponent_of_algebraMap`).
  - Main names: `univ_embeddings`, `infTypeSq`, `isPureType_infTypeSq`, `psiC_sq_of_sub_one_mem`, `psiSq_compat`,
    **`psiSqGross`**, `psiSqData_weight`; `pTwo`, `pThree`, `span_six_eq`, `cTwo`, `cThree`,
    `conductorExponent_psiSq`, **`finiteConductor_psiSq`**, `unitaryIdealWeight_psiSq`,
    **`LSeries_unitaryIdealWeight_psiSq`**; `mellinConst_psiSq`, `heckeEpsilon_psiSq`, `LambdaRS`,
    **`differentiable_LambdaRS`**, **`LambdaRS_eq`**, `conj_LambdaRS_conj`, **`LambdaRS_five_sub`**,
    **`rootNumberRS_eq_one_or`**, `LRSEntire`, **`differentiable_LRSEntire`**, **`LRSEntire_eq`**.
  - No named inputs. S75's Hecke functional equation (`heckeXi`, `heckeXiRoot`) is imported unchanged.
- **Statement.**
  - *M2.* Over `Kz = ℚ(ζ₁₂)` with embeddings `τ₁, τ̄₁, τ₅, τ̄₅`, the infinity type `(−4, 0, −2, −2)` is pure of
    weight `−4`, and `Ψ(a)² = τ₁⁴τ₅²τ̄₅²(a)` for `a ≡ 1 mod 6`; 1.213's `IdealData.ofIntegral` makes `Ψ₀²` a
    `Grossencharacter Kz (6)` with ideal weight 1.204's `psiRaw²`.
  - *M3.* `(6) = 𝔭₂²𝔭₃²` with `𝔭₂ = (1 + ζ³)`, `𝔭₃ = (2 − ζ²)` of norms 4 and 9; the conductor exponent is 2 at both
    (depth criterion on `cTwo = 1 + 3(1 + i)ρ`, `cThree = 1 + 2(1 − ρ)`), so **the conductor is exactly `(6)`**, of
    norm 1296. TauCeti's primitive weight is `Ψ₀²`, and its `L`-series on `Re s > 1` is `LRS(s + 2)`.
  - *Functional equation.* The Mellin constant is `432^s Γ_ℂ(s + 2)Γ_ℂ(s)` (`144·1296 = 432²`), `ε = 0`;
    `Λ(s) = 432²·heckeXi(s − 2)` is entire, equals `432^s Γ_ℂ(s)Γ_ℂ(s − 2)L(f₁₆ ⊗ f₂₇, s)` on `Re s > 3`, and
    `Λ(5 − s) = W·Λ(s)`. Since the coefficients are real, applying the equation twice at `s = 4` (where `Λ ≠ 0`)
    gives `W = ±1`, with no Gauss sum. `LRSEntire = Λ·432^{−s}Γ_ℂ(s)⁻¹Γ_ℂ(s − 2)⁻¹` is entire and equals `L` on
    `Re s > 11/4`.
- **Not in Lean.** M4, the sign: `W = +1` numerically (theta inversion to 20 digits; Gauss sum mod `(6)` equal to
  36), floats not asserted; the exact Gauss sum over `(𝓞/6)ˣ` (864 units) is the plan. `L(η(4z)⁶, s)` through
  `psiSq` needs modulus `(2)` (S42's `GaussPsiL` already has that equation by Poisson summation).
- **Classical link.** Hecke, Math. Z. 6 (1920), the functional equation of Grössencharakter `L`-functions; Tate's
  thesis; Rankin–Selberg for CM forms as a Hecke `L`-function of the product character (Shimura 1976). Our link
  that reaches it: 1.204's local Rankin identity at every prime, 1.213's constructor and S75's `heckeXi`; this closes
  1.204's open functional equation.
- **Open.** M4 (`W = +1` exactly); then the `L`-function side of Tate for `H⁴(E_i² × E_ρ²)` with its functional
  equation.
- **Could parallel.** The other Rankin–Selberg products of weight-3 CM forms (conductors 16, 27, 12, 48 with their
  Hecke characters over `ℚ(ζ₁₂)`), and `L(H²(E_i × E_ρ))` (1.169) by the same constructor.

### 1.224 Gross's formula for 37b1 at all 23 fundamental `D ∈ [−120, 0)` with 37 inert, by exact twisted modular symbols: `g(χ_D)L(f_b, 1)L(f_b ⊗ χ_D, 1) = κ·m_D²` with one `κ ≠ 0`, the five predicted vanishings as theorems; `L(37a1 ⊗ χ_D, 1) ≠ 0` at `D = −7, −4` with `7L₇² = 4L₄²`; Eichler's count `e₁ + 2e₂ = 2h(D)` (8 Dec 2026)

- **Status.** Lean, standard axioms or a subset (132 declarations rechecked by the main session).
  - Files: `TauTrack/Heegner/{BirchManin, ManinPaths, TableChar, Level37Twist}.lean`,
    `TauTrack/GrossZagier/{Gross37Twists, EichlerCount37}.lean`; comment edits in `GrossZagier/Sheet.lean` and the
    witness line of `Heegner/Level37.lean`; sheet `docs/CS-GROSS-ZAGIER-G1.md`; scripts
    `scripts/numerics/{heegner_level37_identities, level37_twists, gross37_twists}.py` (exact assertions; floats only
    as bounded checks).
  - Main names: Birch–Manin `g(ψ)L(f ⊗ ψ̄, 1) = 2πi Σ_a ψ(a)∫₀^{a/m} f`; `ne_zero_of_reduce`, `fareySteps`,
    `twistSum_eq`; `kron` and the character tables; **`L_twist_seven_ne_zero`**, **`L_twist_four_ne_zero`**,
    `seven_mul_L_sq`; **`heckeT_two_cusp37b`**, `reduce37b`, **`L_cusp37b_one`**, `routeCheck_table`,
    `gaussSum_mul_L_twist_b`, **`gross_formula_37b`**, **`gross_formula_37b_sq`**, `gaussSum_sq_b`,
    **`L_twist_b_vanishing`**, **`L_twist_b_ne_zero`**; **`two_mul_card_pic`**.
  - No named inputs. `κ = (2πi/3)Y₂·2πiΩ_b` is an explicit constant (`kappa`); the theorems take a row of
    `grossTable` and a primitive quadratic odd character mod `|D|` (which is `χ_D`; `TableChar` identifies them).
- **Statement.**
  - *37a1 twists.* `L(37a1 ⊗ χ₋₇, 1) ≠ 0` and `L(37a1 ⊗ χ₋₄, 1) ≠ 0` by Birch–Manin and modular symbols reduced to
    two (no cyclic-period obstruction after generalising `ne_zero_of_reduce`); `g·L₇ = 4πi·Y₄`, `L₄ = 2πY₄`, so
    `7L₇² = 4L₄²`.
  - *37b1.* `T₂f_b = 0` (new to the corpus); the 38 Manin symbols reduce to `Y₂, Y₇` by 305 certified relations;
    `L(f_b, 1) = (2πi/3)Y₂ ≠ 0`. For every row, the Farey paths of all `a/|D|` give
    `Σ_a χ_D(a)∫₀^{a/|D|} f_b = m_D²·Ω_b`, `Ω_b = Y₇ − Y₂/2`, where `m_D = e₁ − e₂` is the 37b1-coordinate of
    1.198's Gross point. Hence `g(χ_D)L(f_b, 1)L(f_b ⊗ χ_D, 1) = κ·m_D²` and
    `|D|·L(f_b, 1)²L(f_b ⊗ χ_D, 1)² = −κ²m_D⁴`; `L(f_b ⊗ χ_D, 1) = 0` exactly for `D = −23, −31, −59, −87, −116`.
  - *Eichler at 37.* `e₁ + 2e₂ = 2·#Pic(O_D)` for every row, through TauCeti's `nat_card_pic` and a kernel count of
    reduced forms, so Gross's point `(e₁, e₂, e₂)/2` has degree `h(D)`.
- **Not in Lean.** `κ` as a Petersson norm (numerically `−iκ = 1.28272…`); Gross's formula for all `D` (Eichler's
  formula in general); G1–G4 of Gross–Zagier (sheet `docs/CS-GROSS-ZAGIER-G1.md`: holomorphic projection and the
  non-holomorphic weight-1 Eisenstein series are absent from Mathlib, TauCeti and our corpus; PaperLib has the
  projection and is not ported).
- **Classical link.** Birch (1971) and Manin (1972), twisted modular symbols and continued fractions; Gross, *Heights
  and the special values of L-series* (1987), the formula `L(f, 1)L(f ⊗ χ_D, 1)√|D| = C·m_D²` with `m_D` from the
  Brandt module; Eichler (1955). Our links that reach them: S52's Manin symbols, 1.198's Gross points from the three
  maximal orders at 37, TauCeti's twists and Gauss sums; the meeting point is `m_D² Ω_b`.
- **Open.** `κ` and a general-`D` proof; G1 (calibration script `gz_kernel_37.py` first); then G2–G4 over
  `ℚ(√−7)` (h = 1, `y_K = P`, `L(E^{−7}, 1) ≠ 0` proved).
- **Could parallel.** 11a1 with 1.198's level-11 Gross points (`grossTable11`); Waldspurger's formula for the
  weight-3/2 form attached to 37b1 (the `m_D` as its coefficients); S73's route B embedding counts.

### 1.225 Kolyvagin's Layer B, first part: an abstract Heegner system, the derivative points `P_s` invariant mod `p`, their descent classes `κ_s ∈ H¹(K, E[p])` by an explicit cocycle, and `κ_∅ ≠ 0 ⟺ y_K ∉ pE(K)` (8 Dec 2026)

- **Status.** Lean, standard axioms or a subset (52 declarations rechecked by the main session).
  - Files: `TauTrack/Kolyvagin/{DerivativeInvariance, DescentClass, HeegnerSystem}.lean`; sheet
    `docs/CS-KOLYVAGIN-K1.md` (Layer B section, B1–B8).
  - Main names: `groupRingAct`, **`sub_smul_groupRingAct_prod`**, `sub_smul_groupRingAct_prod_mem`,
    `forall_mem_closure_smul_sub_mem`, **`smul_sum_sub_sum_mem`**; `DescentDatum`, `DescentDatum.ofForall`,
    **`Q_mul`**, `Q_mem_Z1`, `descentCocycle_mem_Z1`, **`descentClass`**, `descentClass_eq_descentClass`,
    **`explicitCoeff1_descentClass`**, `descentClass_eq_kummerMap`; `GaloisLevel`, **`HeegnerSystem`**,
    `derivativePoint`, **`smul_derivativePoint_sub_mem`**, `kappa`, **`exists_basePointCoeff_eq`**,
    `kappa_empty_eq_kummerMap`, **`kappa_empty_ne_zero_iff`**.
  - No named inputs. `HeegnerSystem` is data: levels `K[s]` with Galois groups `Γ_s`, generators `σ_q` of order `m_q`,
    `p ∣ m_q`, `p ∣ a_q`, transversals, points `y_s ∈ E(K[s])` (S1) and the trace relation
    `Tr_{K[s]/K[s∖q]} y_s = a_q y_{s∖q}` (S2). `E(K[s])[p] = 0` (B3) is an explicit hypothesis.
- **Statement.**
  - *B2.* With TauCeti's `sub_one_mul_prod_kolyvaginDerivative`, `(σ_q − 1)D_s y = m_q D_{s∖q} y − a_q D_{s∖q} y'`
    when `N_q y = a_q y'`, so the difference lies in `pA` when `p ∣ m_q, a_q`; checking generators suffices, and
    `P_s = Σ_r r·D_s y_s` is `Γ_s`-invariant mod `pE(K[s])`.
  - *B4.* For `N` open normal, `P ∈ M^N`, `M^N[p] = 0` and `pQ_g = gP − P`: `Q(gh) = gQ_h + Q_g`, `Q = 0` on `N`, and
    `g ↦ gR − R − Q_g` (`pR = P`) is a continuous cocycle with values in `E[p]`. Its class does not depend on `R`, its
    image in `H¹(K, E)` is `−[Q]`, and on `N` it is the Kummer cocycle; if `P ∈ E(K)` the class is TauCeti's
    `kummerMap P`.
  - *S5, B8.* `P_∅ = Tr y_∅` comes from `y_K ∈ E(K)` (proved), and `κ_∅ ≠ 0 ⟺ y_K ∉ pE(K)`.
- **Not in Lean.** B5 (`τκ_s = ε(−1)^{|s|}κ_s` from (S4)); B6 (the local conditions from `−[Q]`, with (h3)
  `E(K_v)[p] = 0` at `v ∣ N`); B7 (the singular parts); B1 (the ring class tower `K[s]` and Heegner points on
  `X₀(N)` over it, a witness of `HeegnerSystem`).
- **Classical link.** Kolyvagin (1990); Gross (1991), §§3–4: the derivative `D_ℓ = Σ iσ_ℓ^i`, Proposition 3.6
  (invariance mod `p`) and the descent class `c(n)`. Our links that reach them: TauCeti's derivative operators,
  continuous cocycles and Kummer map; 1.221's Theorem B as the target.
- **Open.** B5, B6, B7, then B1 and the 11a1 instance with lane A's (h5) (1.217).
- **Could parallel.** The same `HeegnerSystem` interface for Rubin's cyclotomic units (TauCeti's
  `ExtendedCyclotomicNumber`), giving the class-group bound of Thaine–Kolyvagin–Rubin.

### 1.226 Kolyvagin's Layer B, step B5: eigenvalues of complex conjugation on Kolyvagin classes, `τκ_s = ε(−1)^{|s|}κ_s`, from (S4) and linearity of descent classes (10 Dec 2026)

- **Status.** Lean, standard axioms or a subset (29 new/updated declarations checked with `#print axioms`).
  - Files: `TauTrack/Kolyvagin/{DescentConj, HeegnerSigns}.lean`; additions to
    `TauTrack/Kolyvagin/{DerivativeInvariance, DescentClass, HeegnerSystem}.lean`.
  - Main names: `groupRingInv`, `map_groupRingAct`, `groupRingAct_smul`, `kolyvaginDerivative_inv_add_mem`,
    **`prod_kolyvaginDerivative_inv_sub_mem`**, **`sum_smul_sub_sum_mem`**; `DescentDatum.{add, zsmul, ofNsmul}`,
    `descentClass_{congr, add, zsmul, ofNsmul}`, **`descentClass_eq_zsmul`**; `HeegnerSystem.smul_derivative_sub_mem`;
    `pointEquiv`, `conjPoint`, `conjGal`, `DescentDatum.conj`, **`DescentDatum.galoisConj_descentClass`**;
    `HeegnerConj`, `HeegnerConj.conjA`, `t_mem_nsmulRange`, `conjA_derivative_sub_mem`,
    **`conjA_derivativePoint_sub_mem`**, **`HeegnerConj.galoisConj_kappa`**.
  - No named inputs. `HeegnerConj` packages (S4): `τ` normalises each `G_{K[s]}` and inverts `Γ_s`, and
    `τy_s = εσ'_s y_s + t_s` with `t_s` torsion of order prime to `p`.
- **Statement.**
  - *Inversion of derivatives.* In `ℤ[Γ]`, `D(σ⁻¹) + D(σ) ∈ (m)` when `σ^m = 1` (from TauCeti's change-of-generator
    lemma at `m − 1`), hence `∏_{q∈s} D(σ_q⁻¹) ≡ (−1)^{|s|} ∏_{q∈s} D(σ_q) mod p` when `p ∣ m_q`. Two transversal sums
    of a `Γ₁`-invariant (mod `p`) element agree mod `p`.
  - *Linearity & conjugation of descent classes.* `P' = zP + pT` (`T ∈ M^N`) gives `κ(P') = zκ(P)`. Conjugation by `τ`
    intertwines the cocycles on the nose: `galoisConj τ (κ(P)) = κ(τP)`.
  - *B5.* For any `HeegnerConj`, `t_s ∈ pE(K[s])`, `R_s⁻¹ σ'_s` is again a transversal, so
    `τP_s ≡ ε(−1)^{|s|} P_s mod pE(K[s])`, and **`galoisConj k K σ₀ W p τ (H.kappa hA hm s) = (ε * (-1)^s.card) • H.kappa hA hm s`**.
- **Not in Lean.** B6 (local Selmer conditions `IsSelmerAway`, with (h3) at `v ∣ N`); B7 (finite–singular relation (A4)
  and assembly into `IsKolyvaginFamily`); B1 (the ring class tower `K[s]` and Heegner points on `X₀(N)` over it).
- **Classical link.** Gross (1991), Proposition 5.4; Rubin, *Euler Systems* (2000), §4.4.
- **Open.** B6, B7, then B1 and the 11a1 instance.
- **Could parallel.** Any anticyclotomic Euler system with a dihedral involution (e.g. Heegner points on Shimura curves
  or Gross–Kudla–Schoen diagonal cycles).

### 1.227 Kolyvagin's Layer B, steps B6–B7 and full Layer A + B assembly: local Selmer conditions, finite–singular relation (A4), and `Sel_p(E/K) = 𝔽_p · κ_∅` from a Heegner system (10 Dec 2026)

- **Status.** Lean, standard axioms only (`[propext, Classical.choice, Quot.sound]`; all 37 public declarations across
  the three new files checked with `#print axioms`; 0 warnings, 0 forbidden tokens, ≤ 100 chars/line).
  - Files: `TauTrack/Kolyvagin/{HeegnerLocal, FiniteSingular, HeegnerSingular}.lean`.
  - Main names:
    - B6 (`HeegnerLocal.lean`, 13 declarations): `DescentDatum.pointRes_classQ_eq_zero`,
      `pointRes_toPointH1_descentClass_eq_zero_of_split`,
      `pointRes_toPointH1_descentClass_eq_zero_of_subsingleton`,
      `DescentDatum.torsionRes_descentClass_mem_unramified`,
      `DescentDatum.pointRes_toPointH1_descentClass_eq_zero_of_unramified`,
      `natCard_H2_torsionCoeff`, `natCard_H1_torsionCoeff_of_not_dvd`,
      `subsingleton_H1_torsionCoeff_of_eq_zero`, `pointRes_toPointH1_eq_zero_of_localTorsion_eq_zero`,
      `DescentDatum.isSelmerAway`, **`HeegnerSystem.isSelmerAway_kappa`**,
      **`HeegnerSystem.kappa_empty_mem_selmerSpace`**.
    - B7 core (`FiniteSingular.lean`, 15 declarations): `natCard_ker_nsmul_le_of_coprime`,
      `natCard_ker_nsmul_pow_mul_le`, `range_nsmul_eq_ker_nsmul_of_card_eq_mul`,
      **`exists_nsmul_eq_of_involution`**, `quadFrob`, `quadFrob_quadFrob`,
      `mem_range_algebraMap_of_pow_card_eq`, `natCard_fixedPoints_quadFrob`,
      `natCard_ker_quadFrob_sub_id`, `natCard_ker_quadFrob_add_id`,
      `natCard_torsion_quadFrob_le`, **`exists_nsmul_eq_of_quadFrob_combo`**,
      `exists_nsmul_eq_of_reductionHom_mem_nsmul`, `kummerMap_eq_zero_of_reductionHom_mem_nsmul`,
      **`DescentDatum.reductionHom_Q_eq_zero_of_mem_unramified`**.
    - B7 + Assembly (`HeegnerSingular.lean`, 9 declarations): `HeegnerSystem.partialDerivativePoint`,
      `HeegnerSystem.incl_sum_derivative_eq_derivativePoint`, **`HeegnerSystem.Q_eq_of_res_eq_sigma`**,
      `DescentDatum.torsionRes_descentClass_eq_kummerMap_of_split`,
      `integralModel_map_residue_eq_baseChange`, **`KolyvaginPlace.exists_torsion_quadFrob_ne`**,
      **`HeegnerSystem.locAt_not_mem_unramifiedAt`**, **`HeegnerSystem.isKolyvaginFamily`**,
      **`HeegnerSystem.selmerSpace_eq_span`**.
  - No named inputs.
- **Statement.**
  - *B6 (local Selmer conditions).* A descent class `κ_s` lies in `IsSelmerAway (W⁄K) p S` when every finite place
    `v ∉ S` is either split in `K[s]` (covering `v ∣ p` under (h1)), good unramified away from `p` (inertia fixes
    `p`-th parts, so `torsionRes κ_s ∈ H¹_ur = im(kummerMap)`), or bad away from `p` with `E(K_v)[p] = 0` ((h3),
    giving `#H¹(K_v, E[p]) = #E(K_v)[p]² = 1` by Tate local Euler characteristic and Weil self-duality). Unconditionally,
    `κ_∅ ∈ Sel_p(E/K)`.
  - *B7 (finite–singular relation (A4)).* For `q ∈ s` and an inertia lift `g_q` of `σ_q` at a Kolyvagin place `ℓ` of
    good reduction, `Q_s(g_q) = (m_q/p) • D' y_s − (a_q/p) • P_{s\q}` on the nose. If `κ_s` were unramified at `w`,
    then `Q_s(g_q)` reduces to `0` over a finite local extension `F/K_w` where `D' y_s` is defined, so by the
    Frobenius congruence (S3) and descent along `𝓀[K_w] ↪ 𝓀[F]`, `m' • Fr(red P_{s\q}) − a' • red P_{s\q} = 0` on the
    reduced curve `C(𝓀[K_w])`. Since `Fr² = 1`, `#C(𝓀[K_w])^{Fr=±1} = q + 1 ∓ a_q = p(m' ∓ a')`, and `Fr` is neither
    `+1` nor `−1` on `C(𝓀[K_w])[p]` (because `I_w` and `frobSq` fix `E[p]` and generate `G_{K_w}` topologically while
    `frobLift k_v` restricts to the `q`-power Frobenius on `𝓀[K_w]`), elementary finite-abelian-group counting forces
    `red P_{s\q} ∈ p C(𝓀[K_w])`, hence `P_{s\q} ∈ p E(K_w)` by Henselian lifting, hence `locAt ℓ κ_{s\q} = 0`.
  - *Full Layer A + Layer B assembly.* **`HeegnerSystem.selmerSpace_eq_span`**: under the hypotheses of Theorem B
    (`SelmerSystem.lean`) and a Heegner system satisfying B5–B8 (`HeegnerConj`, `IsSelmerAway`, finite–singular (A4),
    and `y_K ∉ p E(K)`), **`selmerSpace (W⁄K) p = Submodule.span (ZMod p) {H.kappa hA hm ∅}`**.
- **Not in Lean.** B1 (`RingClassTower.lean`: ring class fields `K[s]`, `Gal(K[nℓ]/K[n])` cyclic of order `ℓ + 1`,
  splitting and total ramification at `λ`); H2 (Heegner points `y_n ∈ E(K[n])` on `X₀(N)` satisfying (S1)–(S5)); the
  11a1 instantiation with lane A's (h5) (1.217).
- **Classical link.** Kolyvagin (1990); Gross, *Kolyvagin's work on modular elliptic curves* (1991), §§3–6, 10.
- **Open.** B1 (`RingClassTower.lean`, done in 1.228), then H2 and the 11a1 instance.
- **Could parallel.** Cyclotomic / Stark–Heegner Euler systems plugging into the same Layer A + Layer B machine.

### 1.228 Kolyvagin's Layer B, steps B1 and B3: the ring class tower `K[f] = ringClassField (intAddMulOrder K f)` and uniform torsion vanishing `E(L)[p] = 0` in every finite abelian extension `L/K` (10 Dec 2026)

- **Status.** Lean, standard axioms only (`[propext, Classical.choice, Quot.sound]`; all 21 public declarations in
  `TauTrack/Kolyvagin/RingClassTower.lean` checked with `#print axioms`; 0 warnings, 0 forbidden tokens, ≤ 100 chars/line).
  - File: `TauTrack/Kolyvagin/RingClassTower.lean`.
  - Main names:
    - Abelian Galois levels: `AbelianGal`, `AbelianGal.mulEquiv`, **`abelianGaloisLevel`**, `abelianGaloisLevel_N`,
      `abelianGaloisLevel_N_le`, `abelianGaloisLevel_incl_map`.
    - B3 (torsion vanishing): **`eq_zero_of_commutator_fix`**, **`torsion_eq_zero_of_isAbelianGalois`**.
    - Local–global Galois bridges: `absoluteGaloisGroupMap_mem_fixingSubgroup_of_isUnramifiedAt`,
      `absoluteGaloisGroupMap_mem_fixingSubgroup_of_splits`,
      **`exists_mem_inertia_restrictNormal_eq_of_forall`**.
    - B1 (ring class tower): `ringClassFieldOf`, `ringClassFieldOf_one`, `ringClassFieldOf_le`,
      `isUnramifiedAt_ringClassFieldOf`, `inertia_le_fixingSubgroup_ringClassFieldOf`,
      `ncard_primesOver_ringClassFieldOf_of_inert`, `localGalois_le_fixingSubgroup_ringClassFieldOf_of_inert`,
      `finrank_ringClassFieldOf_mul_unitIndex`, **`finrank_ringClassFieldOf_mul`**,
      **`finrank_ringClassFieldOf_mul_over`**, **`inertia_ringClassFieldOf_mul_eq`**,
      **`inertia_surjective_ringClassFieldOf_mul`**, **`isCyclic_fixingSubgroup_ringClassFieldOf_mul`**.
  - No named inputs.
- **Statement.**
  - *Abelian Galois levels.* Every finite abelian `L : IntermediateField K (SeparableClosure K)` gives a `GaloisLevel`
    for `W/K` with commutative group `AbelianGal K L ≃* Gal(L/K)`, open normal subgroup `L.fixingSubgroup`, and point
    module `(W⁄L).toAffine.Point`.
  - *B3 (`E(L)[p] = 0` for every finite abelian `L/K`, uniformly for all odd `p` including `p = 3`).* From
    `RhoBarSurjective W p`, `[K : k] = 2`, `p ≠ 2`, and `IsUnit (p : K)`, the shears `u = [[1, 1], [0, 1]]` and
    `l = [[1, 0], [1, 1]]` lie in `ρ̄_p(G_K)` as squares; setting `w = u l⁻¹ u = [[0, 1], [-1, 0]]`, the single
    commutator `[w, u] ∈ [G_K, G_K]` acts as `(a, c) ↦ (a − c, 2c − a)`, which has no nonzero fixed vector in any
    characteristic. Since `[G_K, G_K] ≤ L.fixingSubgroup`, `E(L)[p] = 0`.
  - *B1 (ring class tower `K[f] = ringClassField (intAddMulOrder K f)` for a quadratic field `K`).*
    - `K[1]` is the Hilbert class field (`ringClassFieldOf_one`); `f ∣ g → K[f] ≤ K[g]` (`ringClassFieldOf_le`).
    - Every place `v ∤ f 𝓞 K` is unramified in `K[f]`, so local inertia `I_{K_v}` maps into `K[f].fixingSubgroup`
      along every embedding `τ : Kˢ →ₐ[K] K_vˢ`.
    - Every inert prime `v = (ℓ)` with `ℓ ∤ f` splits completely in `K[f]` (since `ℓ ∈ O_f`), so all of `G_{K_v}` maps
      into `K[f].fixingSubgroup` (feeding `hsplit` in B6 and B7).
    - Step degree: `[K[fℓ] : K] · [(𝓞 K)ˣ : O_{fℓ}ˣ] = [K[f] : K] · [(𝓞 K)ˣ : O_fˣ] · (ℓ + 1)`; for imaginary quadratic
      `K` with `f ≠ 1` or `disc K ∉ {-3, -4}`, `[K[fℓ] : K[f]] = ℓ + 1`.
    - Total ramification & inertia surjection: for every prime `w` of `K[fℓ]` above an inert `v = (ℓ)` (`ℓ ∤ f`),
      `w.asIdeal.inertia Gal(K[fℓ]/K) = Gal(K[fℓ]/K[f])` (proved via the conductor of `M = K[fℓ] ^ I_w` dividing `O_f`
      and global CFT norm limitation), and every `σ ∈ Gal(K[fℓ]/K[f])` lifts along any `τ` to an element of
      `separableClosureInertiaSubgroup (v.adicCompletion K)` (feeding `hram` in B7).
    - Cyclicity: since `e(w/v) ∣ ℓ + 1` is prime to `ℓ`, ramification is tame (`G₁ = 1`), so `Gal(K[fℓ]/K[f]) = G₀`
      embeds in `G₀ / G₁` and is cyclic (`isCyclic_ramificationGroupGraded_zero`).
- **Not in Lean.** H2 (Heegner points `y_n ∈ E(K[n])` on `X₀(N)` satisfying (S1)–(S5)); dihedral complex-conjugation
  action on `Gal(K[f]/K)` (part of H2/(S4)); the 11a1 instantiation combining Layers A + B + B1 + B3 + H2 + lane A's
  (h5) (1.217).
- **Classical link.** Cox, *Primes of the Form x² + ny²*, §§7, 9; Gross, *Kolyvagin's work on modular elliptic curves*
  (1991), §§2–3.
- **Open.** H2 (Heegner points on `X₀(N)` over `K[n]`) and the 11a1 instantiation.
- **Could parallel.** Ring class towers for any imaginary quadratic field and arbitrary odd prime `p` (including `p = 3`).

### 1.229 Generic Shimura–Shintani lift unfolding for `KDatum` and the `(0, n)`-terms at `D = −3` (10 Dec 2026)

- **Status.** Lean, standard axioms only (`[propext, Classical.choice, Quot.sound]`; all 23 public declarations in
  `TauTrack/ShimuraKohnen/LiftUnfoldD.lean` and all 35 public declarations in `TauTrack/ShimuraKohnen/LiftZeroM3.lean`
  checked with `#print axioms`; 0 warnings, 0 forbidden tokens, ≤ 100 chars/line).
  - Files: `TauTrack/ShimuraKohnen/LiftUnfoldD.lean`, `TauTrack/ShimuraKohnen/LiftZeroM3.lean`.
  - Main names:
    - Generic unfolding (`LiftUnfoldD.lean`): `KDatum.what_T`, `KDatum.twTermD_T`, `KDatum.twKerTerm`,
      **`KDatum.hasSum_twKerVD`**, `KDatum.twKerTerm_S`, `KDatum.twKerTerm_T`, `KDatum.termDensity`,
      **`KDatum.termDensity_smul`**, `KDatum.unfoldG`, `KDatum.unfoldG_periodic`,
      **`KDatum.liftDensity_eq_tsum_unfoldG`**, **`KDatum.shkLift_eq_strip`**.
    - `(0, n)`-terms at `D = −3` (`LiftZeroM3.lean`): `TwistDatum.twTermD_zero_n`,
      `MinusThree.whatV_zero`, `MinusThree.what_zero`, `MinusThree.twTermM3_zero_n`,
      `MinusThree.tjF3`, **`MinusThree.iteratedDeriv_tjF3`**, **`MinusThree.norm_tjF3_le`**,
      **`MinusThree.hasSum_iteratedDeriv_tjF3`**, **`MinusThree.norm_iteratedDeriv_tjF3_le`**,
      `MinusThree.hMuOf`, **`MinusThree.hasSum_termDensity_zero_n`**.
  - No named inputs.
- **Statement.**
  - *Generic unfolding (`KDatum`).* For any `KDatum` with twist `t = |D|`, the `s^λ` kernel splits into lattice terms
    `twKerTerm` with prefactor `y / √t` and termwise `SL₂(ℤ)`-equivariance `termDensity_smul`. Grouping nonzero
    `(m, n) ∈ ℤ² \ {(0, 0)}` into `Γ_∞ \ SL₂(ℤ)`-orbits gives `liftDensity = ∑_{[γ]} unfoldG(γτ)` with factor `2y / √t`,
    and under strip integrability `KDatum.shkLift H z = (2y / √t) ∫_{strip} unfoldG H z τ dμ(τ)`.
  - *`(0, n)`-terms at `D = −3`.* The `D = −3` Gauss table evaluates `Ŵ_μ(0, b, n) = [b ≡ 3μ (mod 6)] · χ₋₃(n) · i√3`,
    so both plus-space components `h₀` (even `J`) and `h₁` (odd `J`) survive in `twTermM3_zero_n`. Differentiating
    `tjF3` `λ` times at `s = 0` yields
    `∂_s^λ T_J|₀ = i√3 · χ₋₃(n) · e(Jxn) · e(3J²τ/4) · (√3/2)^λ · dKer λ y (yn/√3) (√3 J/2) v`,
    with Cauchy bound `‖∂_s^λ T_J|₀‖ ≤ λ! (12/(πy²))^λ √3 e^{−πy²n²/(4v)} e^{πy²/(48v)} e^{−3πJ²v/4}` on `n ≥ 1`, and
    `kdM3.termDensity H z τ (0, n) = ∑_{J : ℤ} h_{J mod 2}(τ) · conj(∂_s^λ T_J|₀) · v^{λ + 1/2}`.
- **Not in Lean.** The `(n, J)` strip domination, `u`-integral picking `c(3J²)`, `v`-integral via `vKer_neg`, match with
  `shimuraLift (λ + 1) c 3`, level-9 adjoint `Φ*_{-3}`, and closing Kohnen–Zagier at `D = −3`.
- **Classical link.** Borcherds (1998) unfolding on `A₁ ⊕ U` twisted by `χ₋₃`; Kohnen (1985), §2.
- **Open.** `LiftFourierM3`, `LiftCuspM3`, level-9 adjoint, and closing Kohnen–Zagier at `D = −3`.
- **Could parallel.** Any odd fundamental discriminant `D < 0` using `LiftUnfoldD` plus its `(0, n)` Gauss table.

### 1.230 The `D = −3` Shimura–Shintani lift is Shimura's lift at `t = 3`, and `Φ_{-3}(φ_{10,1}) = 1024√3·ΔE₆` (10 Dec 2026)

- **Status.** Lean, standard axioms only (`[propext, Classical.choice, Quot.sound]`; all 28 public declarations in
  `TauTrack/ShimuraKohnen/LiftFourierM3.lean` and all 34 public declarations in `TauTrack/ShimuraKohnen/LiftCuspM3.lean`
  checked with `#print axioms`; 0 warnings, 0 forbidden tokens, ≤ 100 chars/line).
  - Files: `TauTrack/ShimuraKohnen/LiftFourierM3.lean`, `TauTrack/ShimuraKohnen/LiftCuspM3.lean`.
  - Main names:
    - Fourier & strip integrals (`LiftFourierM3.lean`): `exists_norm_hMu1_le`, `exists_norm_hMu_sum_le`,
      `tTM3`, `majTM3`, `hasSum_tTM3`, `exists_majorantM3_le`, **`tsum_lintegral_tTM3_ne_top`**,
      `measurable_unfoldG_M3`, `lintegral_strip_unfoldG_M3_ne_top`, **`shkLiftM3_eq_strip`**,
      `hMu1_eq_cexp_mul_qser`, `integral_Ico_hMu1_mul`, **`integral_Ico_hMuOf_mul`**,
      `integral_Ico_tTM3`, **`integral_strip_tTM3`**.
    - Cusp form & witness (`LiftCuspM3.lean`): `leg3_mul`, `kronDisc_neg_three`, **`twistAF_three`**,
      `hasSum_integral_strip_tTM3`, `integral_strip_tTM3_of_nonneg`, `liftCM3`, `liftCM3_nine`,
      `vKer_neg_m3`, `prefactor_mul_integral_strip_tTM3_neg`, **`hasSum_shkLiftM3`**, `liftCoeffM3`,
      `shimuraLift_three_apply`, `shkLiftM3_eq_qser`, **`shkCuspM3`**, `liftCoeffM3_eq_hecke`,
      **`shkCuspM3_hTen_apply`**, **`shkLiftM3_hTen_apply`**.
  - No named inputs.
- **Statement.**
  - *Domination & unconditional unfolding.* The majorant `majTM3` (with `|h₀| + |h₁|`) simultaneously proves
    `measurable_unfoldG_M3` and `lintegral_strip_unfoldG_M3_ne_top` (skipping a separate `LiftDominateM3`), giving
    `kdM3.shkLift H z = (2y / √3) ∫_{strip} kdM3.unfoldG H z dμ` unconditionally.
  - *Both-parity `u`-integral and `v`-integral.* Orthogonality on `[0, 1)` picks `c(3J²)` for both even `J` (from `h₀`)
    and odd `J` (from `h₁(τ) = e(3τ/4) Σ c(4m+3)q^m`, where the `e(3x/4)` phase cancels `e(−3J²x/4)`). Evaluating
    `VIntegral.vKer` at `w₀ = yn/√3`, `j = √3J/2` kills `J ≥ 0` and gives
    `Φ_{-3}(z) = C_λ^{(−3)} Σ_{n, J ≥ 1} χ₋₃(n) n^{λ−1} c(3J²) e(Jnz)` with `C_λ^{(−3)} = −2√3 i (2i)^λ`.
  - *Cuspidality and `φ_{10,1}` witness.* `shkCuspM3 H` is a weight-`2λ` cusp form for `SL(2, ℤ)` with coefficients
    `C_λ^{(−3)} · shimuraLift (λ + 1) H.coeff 3`. At `λ = 9`, `C₉^{(−3)} = 1024√3` and `c(3) = 1` give
    **`Φ_{-3}(phiTenPlus) = 1024√3 · ΔE₆`**.
- **Not in Lean.** Level-9 adjoint `Φ*_{-3}` (Phase D) and closing Kohnen–Zagier at `D = −3` with `P₃` (Phase E).
- **Classical link.** Kohnen (1985), §2; Shintani (1975); Niwa (1975).
- **Open.** Level-9 adjoint `Φ*_{-3}` and closing Kohnen–Zagier at `D = −3`.
- **Could parallel.** Any odd fundamental discriminant `D < 0`.

### 1.231 Generic `KDatum` adjoint, level-9 Fourier unfolding at `D = −3`, and unconditional Kohnen–Zagier at `D = −3` with `L(ΔE₆ ⊗ χ₋₃, 9) > 0` (10 Dec 2026)

- **Status.** Lean, standard axioms only (`[propext, Classical.choice, Quot.sound]`; all 137 public declarations across
  `TauTrack/ShimuraKohnen/AdjointD.lean` (46), `TauTrack/ShimuraKohnen/AdjointM3.lean` (76), and
  `TauTrack/ShimuraKohnen/KohnenZagierM3.lean` (15) checked with `#print axioms`; 0 warnings, 0 forbidden tokens,
  ≤ 100 chars/line).
  - Files: `TauTrack/ShimuraKohnen/AdjointD.lean`, `TauTrack/ShimuraKohnen/AdjointM3.lean`,
    `TauTrack/ShimuraKohnen/KohnenZagierM3.lean`.
  - Main names:
    - Generic `KDatum` adjoint & `PlusPair` (`AdjointD.lean`): `KDatum.norm_twKerD_le_kerCv`,
      `KDatum.continuous_twKerD_prod`, `KDatum.adjMu`, **`KDatum.lift_adjoint`**,
      **`KDatum.exists_norm_adjMu_le_exp`**, `KDatum.adjC`, `KDatum.plusLaws_adjC`,
      `KDatum.continuous_adjC`, `KDatum.isBigO_nY_adjC`, **`KDatum.adjPair`**.
    - Level-9 adjoint Fourier coefficient at `D = −3` (`AdjointM3.lean`): `discrim_mod_twelve_nine`,
      `integral_kerTermM3_u`, **`adjFourierM3_eq`**, `wM3_one_smul`, `orbitDM3Equiv`,
      **`integral_fdo_nine_eq`**, `isFundamentalDiscr_neg_three`, `chiNeg3`, `twistF3`,
      `twistF3_fricke`, `rayF3`, `analyticOnNhd_rayF3`, **`rayF3_eq`**, `gaussSum_chiNeg3` (`= i√3`),
      `sum_leg3_deltaE6` (`= −i√3 F(w)`), `integral_unfoldDM3_deltaE6`, `sqrt_mul_integral_unfoldDM3`,
      **`adjFourierM3_deltaE6`**.
    - Closing identity & nonvanishing (`KohnenZagierM3.lean`): `L_deltaE6_chiNeg3_nine`,
      `L_deltaE6_chiNeg3_nine_im_eq_zero`, `bAdj3`, `adjPairM3_fourier`, `integral_fdo_uWN_adjM3`,
      `KohnenZagierMinusThree`, **`kohnenZagierMinusThree`**, **`L_deltaE6_chiNeg3_nine_pos`**,
      **`L_deltaE6_chiNeg3_nine_ne_zero`**.
  - No named inputs.
- **Statement.**
  - *Generic `KDatum` adjoint (`AdjointD.lean`).* For any `T : KDatum`, `T.lift_adjoint` establishes
    `⟨Φ_T h, f⟩ = 4^{λ+½} ⟨h, Φ*_T f⟩` on `𝒟ᵒ × 𝒟ᵒ`, `T.exists_norm_adjMu_le_exp` proves exponential cusp decay
    `|(Φ*_T f)_μ(τ)| ≤ D √v e^{−π(v − 1)/(2 T.t)}` on `v ≥ 1` (the `a = b = 0` kernel part meets the zero constant
    term of `f`), and `T.adjPair : PlusPair` packages `Φ*_T(ΔE₆)` for pairing against any Poincaré series `P_N`.
  - *Level-9 Fourier coefficient at `D = −3` (`AdjointM3.lean`).* For `kdM3` (`t = 3`, `μ = 1`), the `u`-integral
    against `e(−3u/4)` keeps `Δ(Q) = 9`, which decomposes via TauCeti's `Split.Classes` into
    `PSL₂(ℤ) × Fin 3 ≃ {Q // Δ(Q) = 9}` with representatives `[0, 3, c]`. Shearing `x = yt − c/3`, applying Birch's
    identity with `g(χ₋₃) = i√3`, evaluating the level-9 ray integral `rayF3` of `ΔE₆ ⊗ χ₋₃` (Fricke involution at
    level `9`), and integrating the Gaussian `e^{−3πvt²}` gives
    `∫₀¹ (Φ*_{-3} ΔE₆)₁(u + iv) e(−3u/4) du = (3/2)⁹ · 8!/π⁹ · L(ΔE₆ ⊗ χ₋₃, 9) · e^{−3πv/2}`.
  - *Kohnen–Zagier at `D = −3` and positivity (`KohnenZagierM3.lean`).* Pairing `kdM3.adjPair` with `P₃`
    (`PoincarePairingN`, `N = 4·1 − 1² = 3`, STRUCTURES 1.214), using `Φ_{-3}(phiTenPlus) = 1024√3 · ΔE₆` (1.230) and
    reality of `L(ΔE₆ ⊗ χ₋₃, 9)` (from `TwistCentral.L_twistOne_chiD_center`), yields with no hypothesis:
    **`c(3)² / ⟨h, h⟩ = (8!/π⁹) · 3^{17/2} · L(ΔE₆ ⊗ χ₋₃, 9) / ⟨ΔE₆, ΔE₆⟩`** (`kohnenZagierMinusThree`).
    Since `c(3) = 1 ≠ 0` and both Petersson norms are positive, **`L(ΔE₆ ⊗ χ₋₃, 9) > 0`** (and `≠ 0`) follows
    immediately with no numerical bound (`L_deltaE6_chiNeg3_nine_pos`, `L_deltaE6_chiNeg3_nine_ne_zero`).
- **Not in Lean.** Other discriminants `D = −7, −8`, general fundamental `D < 0` (uniform Weil intertwining identity),
  and weight `22` (`λ = 11`).
- **Classical link.** Kohnen–Zagier, *Invent. Math.* 64 (1981), Thm. 1; Kohnen, *Math. Ann.* 271 (1985), §§1–2.
- **Open.** Next fundamental discriminants (`D = −7, −8`) and the uniform genus-character intertwining for all `D < 0`.
- **Could parallel.** Every fundamental `D < 0` in Kohnen–Zagier's formula (reusing `AdjointD`, `LiftUnfoldD`,
  `PoincarePairingN`, `TwistCentral`, and `Split.Classes`).

### 1.232 Exact root number `W = +1` and symmetric functional equation for `L(f₁₆ ⊗ f₂₇, s)` (`PsiSqRoot`)
- **Status.** Lean, standard axioms only (`[propext, Classical.choice, Quot.sound]` or subset; all 68 public
  declarations across `TauTrack/HodgeRho/PsiSqResidue.lean` (21), `TauTrack/HodgeRho/PsiSqGaussSum.lean` (38), and
  `TauTrack/HodgeRho/RankinPsiSqSign.lean` (9) checked with `#print axioms`; 0 warnings, 0 forbidden tokens,
  ≤ 100 chars/line, pure kernel `decide` with no `native_decide`).
  - Files: `TauTrack/HodgeRho/PsiSqResidue.lean`, `TauTrack/HodgeRho/PsiSqGaussSum.lean`,
    `TauTrack/HodgeRho/RankinPsiSqSign.lean`.
  - Main names:
    - Residue character (`PsiSqResidue.lean`): `chiI_sq`, `w24_sixteen`, `rhoSq`, `chiR_sq`, `psiC_sq_coord`,
      `finitePart_conductor_psiSqGross`, `idealShift_psiSqGross`, `finiteCharacter_psiSq_apply`,
      **`residueCharacter_psiSq_coord`**, `omega6`, `omega6_sq`, `omega6_cube`, `omega6_six`, `sgnExp`, `rhoExp`,
      **`residueCharacter_psiSq_coord_omega6`**.
    - Different ideal & Gauss sum (`PsiSqGaussSum.lean`): `minpoly_zeta_int`, **`differentIdeal_Kz`**, `y0Val`,
      `y0Val_mul_six_mul_diff`, `spanSingleton_y0Val_mul`, `DualOf`, `y0Sub`, `hy0Sub`, `trace_coord_int`,
      **`trace_y0Val_mul_coord`**, `fourierChar_div_six`, `traceAddChar_y0Sub_coord`, `quotEquiv`, `z6ToC`, `z6Pow`,
      `z6ToC_z6Pow`, `gaussTermZ`, `z6ToC_gaussTermZ`, `blockSum`, `blockSum_0`..`blockSum_5`, `sum6_blockSum`,
      **`gaussSum_psiSq_y0Sub`**.
    - Root number & symmetric FE (`RankinPsiSqSign.lean`): `psiSqXiData'`, `rootIdeal_psiSqXiData'`,
      `harmonicDegree_psiSqGross`, `tau1_y0Val_pow_four`, `harmonicFactor_psiSqGross_y0Val`,
      **`heckeXiRoot_psiSqXiData'`**, `heckeXi_psiSqXiData'_eq`, **`rootNumberRS_eq_one`**,
      **`LambdaRS_five_sub_eq`**.
  - No named inputs.
- **Statement.**
  - *Primitive residue character (`PsiSqResidue.lean`).* Using `chiI_sq` (`χ_i(g)² = ±g²`) and `chiR_sq`
    (`χ_ρ(g)² = ρ^k g²`), `PsiSqGross.primitive.residueCharacter` on `coord c mod (6)` equals `ω₆^{sgnExp + rhoExp}`
    when `2 ∤ normC c` and `3 ∤ normC c`, and `0` otherwise (`ω₆ = F1Form.w24 ^ 4 = e^{2πi/6}`).
  - *Different ideal & Gauss sum (`PsiSqGaussSum.lean`).* From `minpoly ℤ ζ = X⁴ − X² + 1` and
    `conductor_mul_differentIdeal`, `differentIdeal ℤ (𝓞 Kz) = (4ζ³ − 2ζ)`. Setting `y₀ = (1 − 2ζ²)/36` gives
    `y₀ · 6 · (4ζ³ − 2ζ) = ζ` (a unit), hence `y₀ 𝔣 𝔡 = 1`, `y₀ ∈ 𝔣^∨`, and `Tr_{K/ℚ}(y₀ · coord c) = c₂ / 6`.
    Pulling TauCeti's Gauss sum back along `quotEquiv : (Fin 6)⁴ ≃ 𝓞 Kz ⧸ (6)` and evaluating in `ℤ[ω₆]` (basis
    `{1, ω₆}`) across six `216`-term blocks indexed by `c₀ ∈ Fin 6` by kernel `decide` yields
    `(12, −12) + (0, 0) + (0, 12) + (0, 0) + (24, 0) + (0, 0) = (36, 0)`, i.e. **`τ(Ψ², y₀) = 36`**.
  - *Exact root number and functional equation (`RankinPsiSqSign.lean`).* With explicit `HeckeXiData` `psiSqXiData'`
    at `y₀`, the root ideal is `⊤` (`χ_u(⊤) = 1`), the total harmonic degree is `4` (`(−i)⁴ = 1`), and the harmonic
    factor is `τ₁(y₀)⁴ = 9 / 36⁴ > 0`, so `heckeXiRoot psiSqGross psiSqXiData' = 36 / √1296 = 1`. By the identity
    theorem `heckeXi` is independent of the choice of `HeckeXiData`, and comparing functional equations at `s = 2`
    (where `Λ(4) ≠ 0`) proves **`rootNumberRS = 1`** and **`Λ(5 − s) = Λ(s)`** unconditionally for
    `Λ(s) = 432^s Γ_ℂ(s) Γ_ℂ(s − 2) L(f₁₆ ⊗ f₂₇, s)`.
- **Not in Lean.** Central value `L(f₁₆ ⊗ f₂₇, 5/2)` and its relation to periods / Beilinson–Bloch.
- **Classical link.** E. Hecke, *Math. Z.* 6 (1920), 11–51; J. Neukirch, *Algebraic Number Theory*, Ch. VII, §§6–8;
  R. A. Rankin (1939); A. Selberg (1940); G. Shimura (1976).
- **Open.** Lane C M1–M4 is complete; next lane C items (if pursued) are `H²` inertia invariants or the étale cycle
  class comparison.
- **Could parallel.** Exact root numbers of other Grössencharaktere over cyclotomic fields via explicit `y₀` with
  `y₀ 𝔣 𝔡 = 1` and block-decided Gauss sums in `ℤ[ω_m]`.

### 1.233 Uniform Weil-representation intertwining and `KDatum` for EVERY negative fundamental discriminant `D < 0` (10 Dec 2026)

- **Status.** Lean, standard axioms only (`[propext, Classical.choice, Quot.sound]`; all 132 public declarations across
  `TauTrack/ShimuraKohnen/GaussSign.lean` (27), `TauTrack/ShimuraKohnen/TwistLocal.lean` (58), and
  `TauTrack/ShimuraKohnen/TwistAllD.lean` (47) checked with `#print axioms`; 0 warnings, 0 forbidden tokens,
  ≤ 100 chars/line).
  - Files: `TauTrack/ShimuraKohnen/GaussSign.lean`, `TauTrack/ShimuraKohnen/TwistLocal.lean`,
    `TauTrack/ShimuraKohnen/TwistAllD.lean`.
  - Main names:
    - Quadratic Gauss sum sign & reciprocity product (`GaussSign.lean`): `eRat`, `sum_eRat_zmod`,
      `sum_eRat_sq_odd`, **`quadGaussP_eq`**, `quadGaussP_shift`, `sum_eRat_quad_prime`,
      `oddConjSign`, `conj_quadGaussP_eq`, **`prod_odd_gauss_reciprocity`**.
    - Local Weil-representation intertwining (`TwistLocal.lean`): `chiFormP`, `whatP`,
      **`whatP_fourier`** (every odd prime `p`), `chiForm2`, `what2`, `evenSign`, `what2_fourier_one`,
      `checkM4_all`, `check8_{pos,neg}_*`, **`what2_fourier`** (all four 2-adic cases `D₂ ∈ {1, −4, 8, −8}`).
    - Uniform global datum & immediate lifts/adjoints (`TwistAllD.lean`): `eRat_mul_prod_primes`,
      `sum_fin_prod_eq_prod_sum`, `sum_fin_mul_prod`, `NegFundData`, `negFundData`,
      **`NegFundData.binaryFormGenusChar_eq_prod_chiForm`**, `NegFundData.toTwistDatum`,
      **`NegFundData.what_eq_prod`**, `sign_cancel`, **`NegFundData.sIdentity_toTwistDatum`**,
      `NegFundData.toKDatum`, **`kdD`**, `shkLiftAllD`, `adjPairAllD`, **`lift_adjoint_allD`**.
  - No named inputs.
- **Statement.**
  - *Exact odd-prime Gauss sums and squarefree reciprocity (`GaussSign.lean`).* From
    `TauTrack.Braiding.rankOneModule_gaussSum_eq` (`∑_{μ mod 2n} e(μ²/4n) = (1 + i)√n`), splitting
    `ZMod (2n) ≃ ZMod n × ZMod 2` yields `∑_{x mod p} (x/p) e(x/p) = (if p % 4 = 1 then 1 else i)√p`
    for every odd prime `p` (`quadGaussP_eq`), the complete quadratic sum `sum_eRat_quad_prime`, and by
    quadratic reciprocity the squarefree product
    `∏_{p ∈ S} ((m/p) / p) · conj(g_p) = oddConjSign m · √m` (`prod_odd_gauss_reciprocity`, `m = ∏_{p ∈ S} p`).
  - *Local Weil-representation intertwining (`TwistLocal.lean`).* At every odd prime `p` with `p ∤ u`,
    `∑_{k mod p} e(uρk/p) Ŵ_p^{(u)}(a, 2k, d) = (u/p) · oddConjSign p · √p · Ŵ_p^{(u)}(−d, ρ, a)`
    (`whatP_fourier`, all four divisibility cases on `(a, d)`). At `2`, for all four valid 2-adic pairs
    `(D₂, v₂) ∈ {(1, ≡3 mod 4), (−4, ≡1 mod 4), (8, ≡3 mod 4), (−8, ≡1 mod 4)}`,
    `∑_{ν mod 2t₂} e(v₂ρν/2t₂)(Ŵ₂(0) + (1 − 2μ)Ŵ₂(1))(a, ν, d) = evenSign D₂ v₂ · 2√t₂ · Ŵ₂(μ, −d, ρ, a)`
    (`what2_fourier`, parity sum for `D₂ = 1`, half-periodicity + `ℤ[ζ₈]` kernel `decide` for `D₂ ∈ {−4, 8, −8}`).
  - *Uniform `KDatum` for EVERY negative fundamental discriminant `D < 0` (`TwistAllD.lean`).* Factoring
    `D = D₂ · ∏_{p ∈ S} p*` via TauCeti's `Int.IsFundamentalDiscr.exists_finset_primeDiscriminant` with
    `(D₂, t_odd mod 4) ∈ {(1, 3), (−4, 1), (8, 3), (−8, 1)}`, evaluating TauCeti's `binaryFormGenusChar`
    prime by prime (`binaryFormGenusChar_eq_prod_chiForm`), factoring `Ŵ_μ(a, b, d)` by CRT (`what_eq_prod`),
    and gluing `what2_fourier` with `∏_{p ∈ S} whatP_fourier` via `prod_odd_gauss_reciprocity` and four-case
    root-number sign cancellation (`sign_cancel`) proves `TwistDatum.SIdentity` uniformly for every fundamental
    `D < 0` (`sIdentity_toTwistDatum`). Together with `SL₂(ℤ)`-invariance (`binaryFormGenusChar_smul`),
    oddness (`binaryFormGenusChar_neg`), and character orthogonality at `a = 0`, this constructs
    **`kdD D hD hDneg : KDatum`** for every fundamental `D < 0` — immediately giving the twisted Siegel theta
    `S`/`T`-laws, the Shimura–Shintani lift `shkLiftAllD`, its unfolding (`LiftUnfoldD`), adjointness
    `lift_adjoint_allD`, cusp decay, and `adjPairAllD : PlusPair` (`AdjointD`) uniformly for all fundamental `D < 0`.
- **Not in Lean.** Uniform `(0, n)`-term lift Fourier expansion (`Φ_D(h) = C_D c(|D|) ΔE₆`), uniform
  level-`D²` adjoint unfolding (`b_{|D|} ∝ L(ΔE₆ ⊗ χ_D, 9)`), and the closing uniform Kohnen–Zagier theorem
  for all fundamental `D < 0`.
- **Classical link.** Bruinier–Ono, *Adv. Math.* 246 (2013), Prop. 3.2 (twisted Siegel theta intertwining);
  Gross–Kohnen–Zagier, *Math. Ann.* 278 (1987), §I.2; Kohnen, *Math. Ann.* 271 (1985), §1.
- **Open.** Uniform `LiftFourierAllD`, `AdjointAllD`, and `KohnenZagierAllD` for all fundamental `D < 0` (Phase C–E).
- **Could parallel.** Any weight `2λ` (`λ` odd) and any eigenform in `S⁺_{λ+1/2}`.

### 1.234 Weil positivity equivalences across the S75 explicit-formula tower (`WeilConverse`, `WeilEquivalence`; S80 stages W1–W3)
- **Status.** Lean, standard axioms only (`[propext, Classical.choice, Quot.sound]`; all 57 public declarations across
  `TauTrack/S75/WeilConverse.lean` (29) and `TauTrack/S75/WeilEquivalence.lean` (28) checked with `#print axioms`;
  0 errors, 0 warnings, 0 forbidden tokens, 0 lines > 100 chars; both files use the Lean 4.37 `module` system).
  - Files: `TauTrack/S75/WeilConverse.lean`, `TauTrack/S75/WeilEquivalence.lean`.
  - Main names:
    - Generic converse engine (`WeilConverse.lean`): `summable_analyticOrderNatAt_div_one_add_norm_sq`,
      `norm_bilatFourier_le_div_one_add_norm_sq`, `summable_norm_zeroSide`, `shiftZeroSide`,
      `zeroSide_weilConv_shift_add`, `shiftZeroSide_neg_of_real_sym`, `norm_shiftZeroSide_le_complex`,
      `norm_shiftZeroSide_le_real`, **`eq_zero_of_bounded_zeroExpSum`**, `exists_bump_re_bilatFourier_pos`,
      **`re_eq_half_of_zeroSide_weilConv_nonneg`**, **`re_eq_half_of_explicitFormula_weil_positivity`**,
      **`forall_re_eq_half_iff_explicitFormula_weil_positivity`**, `weilLapReal`,
      **`re_eq_half_of_zeroSide_real_pole_zero_nonneg`**, **`re_eq_half_of_orderLE_real_pole_zero_nonneg`**.
    - Equivalences & Barner–Weil bridge (`WeilEquivalence.lean`):
      **`riemannHypothesis_iff_weilPositivity`**, **`riemannHypothesis_iff_weilPositivity_real_pole_zero`**,
      `barnerArchimedean`, `barnerArchimedeanReal`, `barnerNonArchimedean`, `barnerNonArchimedeanReal`,
      `realWeilConv`, **`barnerArchimedean_eq_neg_zetaArchSide`**, **`tsum_barnerNonArchimedean_eq_primeSide`**,
      **`riemannHypothesis_iff_barnerWeilPositivity`**, **`riemannHypothesis_iff_barnerWeilPositivity_real`**,
      **`dedekindERH_iff_weilPositivity`**, **`dedekindERH_iff_weilPositivity_real_pole_zero`**,
      **`dirichletGRH_iff_weilPositivity`**, **`grh_iff_weilPositivity`**,
      **`IsRayCompletion.heckeGRH_iff_weilPositivity`**, **`rayClassGRH_iff_weilPositivity`**,
      **`heckeClassGRH_iff_weilPositivity`**, `IsCuspCompletion.weil_positivity`,
      **`IsCuspCompletion.grh_iff_weilPositivity`**, **`IsCuspCompletion.grh_iff_weilPositivity_real`**.
  - No named inputs. Pre-work audit also verified all six S75 explicit formulas (`zetaExplicitFormula`,
    `dedekindExplicitFormula`, `dirichletExplicitFormula`, `heckeClassExplicitFormula`,
    `IsRayCompletion.explicitFormula`, `IsCuspCompletion.explicitFormula`) depend only on
    `[propext, Classical.choice, Quot.sound]`, with RH/ERH/GRH never assumed anywhere in the chain.
- **Statement.**
  - *Generic converse (`WeilConverse.lean`).* Let `ξ : ℂ → ℂ` be entire with zeros in `0 ≤ Re ρ ≤ 1` and
    `Σ m_ρ / (1 + ‖ρ‖)² < ∞` (automatic from `OrderLE ξ A`, `A < 2`). Pairing `L = D² − 1/4` with `e^{(s − 1/2)x}`
    gives `‖û(s)‖ ≤ 6 C_u / (1 + ‖s‖)²` on the closed strip, making `zeroSide ξ` absolutely summable on `C²_c`.
    Polarizing `u(t) = φ(t − x) + c φ(t)` at `c = ±1, ±i` bounds `‖B(x)‖ ≤ 2 Re A` for
    `B(x) = Σ m_ρ (φ ⋆ φ̃)^(ρ) e^{(ρ − 1/2)x}` (and for real `g = L φ` when `m_{1 − ρ} = m_ρ`, `B` is even and
    `c = ±1` alone gives `‖B(x)‖ ≤ Re A` while annihilating `ĝ(0) = ĝ(1) = 0`). For any off-line zero `ρ₀`, the
    one-sided Laplace transform `L(z) = ∫_0^∞ B(±x) e^{−zx} dx` is holomorphic on `Re z > 0`, agrees with the
    resolvent `R(z) = Σ c_ρ / (z ∓ (ρ − 1/2))` on `Re z > 1`, and extends across the path-connected punctured
    half-plane `{Re z > 0} \ Z`; multiplying by `z − z₀` forces `c_{ρ₀} = 0`, contradicting a small bump `φ` with
    `Re φ̂(ρ₀) > 0` and `Re φ̂(1 − ρ̄₀) > 0`.
  - *Equivalence tower & Barner–Weil bridge (`WeilEquivalence.lean`).* Combining the converse with the unconditional
    S75 explicit formulas yields full `↔` equivalences between:
    1. `RiemannHypothesis` and Weil positivity for `ζ` (`C²_c(ℝ, ℂ)`, real pole-annihilated `C^∞_c(ℝ, ℝ)`, and the
       real-space Barner–Weil form matching `−zetaArchSide` to
       `(log(4π) + γ) f(0) + ∫_0^∞ (e^{t/2}(f(t) + f(−t)) − 2 f(0)) / (e^t − e^{−t}) dt` and `primeSide` to
       `Σ_p Σ_{k ≥ 1} (log p) p^{−k/2} (f(k log p) + f(−k log p))`);
    2. `DedekindERH K` for every number field `K` (`C²_c(ℝ, ℂ)` and real pole-annihilated `C^∞_c(ℝ, ℝ)`);
    3. `DirichletGRH χ.character` for every primitive `χ ≠ 1` (real or complex), and global `TauCeti.GRH` across all
       moduli and characters;
    4. `HeckeGRH` for every nontrivial ideal class character and every nontrivial (ramified or unramified) primitive
       ray class character `ψ ≠ 1` of any number field `K` (unconditionally via `exists_isRayCompletion`);
    5. critical-line zeros of any automorphic cusp completion `IsCuspCompletion μ Q a F` (both `C²_c(ℝ, ℂ)` and real
       `C^∞_c(ℝ, ℝ)` without pole conditions).
- **Not in Lean.** Stage L of S80 (multiplicity-weighted Li's criterion, `ξ′/ξ` Taylor derivative formula, and GRH Li
  criterion across S75 families).
- **Classical link.** A. Weil (1952); K. Barner, *J. Number Theory* 13 (1981), 399–416; E. Bombieri (2000).
- **Open.** S80 Stage L (`LiCriterion.lean`, `LiDerivative.lean`, `LiCriterionGRH.lean`).
- **Could parallel.** Any future S75 `ExplicitFormulaFor` completion (e.g., higher-degree automorphic `L`-functions)
  gets its Weil positivity equivalence in one line from `forall_re_eq_half_iff_explicitFormula_weil_positivity`.

### 1.235 Li's criterion & Xian-Jin Li's 1997 derivative formula across the S75 tower (`LiCriterion`, `LiDerivative`, `LiEquivalence`; S80 stages L1–L4)
- **Status.** Lean, standard axioms only (`[propext, Classical.choice, Quot.sound]`; all 87 public declarations across
  `TauTrack/S75/LiCriterion.lean` (25), `TauTrack/S75/LiDerivative.lean` (19), and `TauTrack/S75/LiEquivalence.lean`
  (43) checked with `#print axioms`; 0 errors, 0 warnings, 0 forbidden tokens, 0 lines > 100 chars; all three files
  use the Lean 4.37 `module` system).
  - Files: `TauTrack/S75/LiCriterion.lean`, `TauTrack/S75/LiDerivative.lean`, `TauTrack/S75/LiEquivalence.lean`.
  - Main names:
    - Weighted/spectral Li engine & Stage L1 (`LiCriterion.lean`): `liTerm`, `weightedLiCoeff`, `liCoeff`,
      `liCoeffDistinct`, `norm_one_sub_inv_sq`, `liTerm_nonneg_of_re_eq_half`, `liTerm_pos_of_re_eq_half_of_lt_norm`,
      `abs_liTerm_le`, `summable_weightedLiTerm`, `summable_liTerm`, `summable_liTerm_distinct`,
      `weightedLiCoeff_nonneg_of_forall_re_eq_half`, `weightedLiCoeff_pos_of_forall_re_eq_half_of_unbounded`,
      **`exists_ge_forall_cos_ge_half`**, **`forall_re_eq_half_of_weightedLiCoeff_nonneg`**,
      `pair_of_analyticOrderNatAt_one_sub`, `pair_of_analyticOrderNatAt_one_sub_conj`,
      **`forall_re_eq_half_iff_liCoeff_nonneg`**, **`forall_re_eq_half_iff_liCoeff_pos`**,
      **`forall_re_eq_half_iff_liCoeffDistinct_pos`**, `re_digamma_nat_add_ge`,
      **`unbounded_zeros_of_unbounded_logDeriv`**.
    - Xian-Jin Li 1997 derivative formula (`LiDerivative.lean`): `tendstoLocallyUniformlyOn_iteratedDeriv`,
      `iteratedDeriv_inv_sub`, **`hasSum_iteratedDeriv_logDeriv_div_factorial`**,
      `re_logDeriv_one_eq_neg_re_logDeriv_zero_of_one_sub`,
      `re_logDeriv_one_eq_neg_re_logDeriv_zero_of_one_sub_conj`,
      `re_logDeriv_one_eq_tsum_of_one_sub`, `re_logDeriv_one_eq_tsum_of_one_sub_conj`,
      `liCoeff_eq_re_sum_choose_iteratedDeriv_logDeriv_of_one_sub`,
      `liCoeff_eq_re_sum_choose_iteratedDeriv_logDeriv_of_one_sub_conj`,
      **`iteratedDeriv_pow_mul_log_div_eq_sum`**, **`iteratedDeriv_pow_mul_log_eq_sum`**,
      **`liCoeff_eq_re_iteratedDeriv_pow_mul_log_div_of_one_sub`**,
      **`liCoeff_eq_re_iteratedDeriv_pow_mul_log_div_of_one_sub_conj`**,
      **`liCoeff_eq_re_iteratedDeriv_pow_mul_log_of_one_sub`**,
      **`liCoeff_eq_iteratedDeriv_real_log_of_one_sub`**.
    - S75 tower instantiations (`LiEquivalence.lean`): `norm_LSeries_le_of_two_le`,
      **`unbounded_zeros_zetaEntireCompletion`**, `liCoeff_zetaEntireCompletion_eq_re_iteratedDeriv`,
      `liCoeff_zetaEntireCompletion_eq_iteratedDeriv_real`, **`riemannHypothesis_iff_li_nonneg`**,
      **`riemannHypothesis_iff_li_pos`**, **`riemannHypothesis_iff_li_distinct_pos`**,
      **`riemannHypothesis_iff_li_derivative_pos`**, **`riemannHypothesis_iff_li_derivative_real_pos`**,
      `im_dedekindXi_ofReal`, `re_dedekindXi_one_pos`, **`unbounded_zeros_dedekindXi`**,
      `liCoeff_dedekindXi_eq_iteratedDeriv_real`, **`dedekindERH_iff_li_nonneg`**, **`dedekindERH_iff_li_pos`**,
      **`dedekindERH_iff_li_distinct_pos`**, **`dedekindERH_iff_li_derivative_pos`**,
      **`dedekindERH_iff_li_derivative_real_pos`**, **`unbounded_zeros_dirichletXi`**,
      `liCoeff_dirichletXi_eq_re_iteratedDeriv`, **`dirichletGRH_iff_li_nonneg`**, **`dirichletGRH_iff_li_pos`**,
      **`dirichletGRH_iff_li_distinct_pos`**, **`dirichletGRH_iff_li_derivative_pos`**,
      **`grh_iff_li_pos`**, **`grh_iff_li_derivative_pos`**, **`IsRayCompletion.unbounded_zeros`**,
      `IsRayCompletion.liCoeff_eq_re_iteratedDeriv`, **`IsRayCompletion.heckeGRH_iff_li_pos`**,
      **`IsRayCompletion.heckeGRH_iff_li_derivative_pos`**, **`heckeClassGRH_iff_li_pos`**,
      **`heckeClassGRH_iff_li_derivative_pos`**, **`exists_rayCompletion_heckeGRH_iff_li`**,
      **`IsCuspCompletion.unbounded_zeros`**, `IsCuspCompletion.liCoeff_eq_re_iteratedDeriv`,
      **`IsCuspCompletion.grh_iff_li_pos`**, **`IsCuspCompletion.grh_iff_li_distinct_pos`**,
      **`IsCuspCompletion.grh_iff_li_derivative_pos`**.
  - No named inputs.
- **Statement.**
  - *Generic weighted Li engine & Stage L1 (`LiCriterion.lean`).* For any entire `ξ : ℂ → ℂ` with `ξ(0) ≠ 0`, zeros in
    `0 ≤ Re ρ ≤ 1`, weights `1 ≤ w(ρ)` with `Σ w(ρ) / (1 + ‖ρ‖)² < ∞` (covering both `liCoeff` with `w(ρ) = m_ρ` and
    `liCoeffDistinct` with `w(ρ) = 1`), and critical-line pairing (from either `m_{1 − ρ} = m_ρ` or `m_{1 − ρ̄} = m_ρ`),
    `0 ≤ weightedLiCoeff ξ w n` for all `n ≥ 1` forces every zero onto `Re ρ = 1/2`. The proof splits into the finite
    maximizing set `S = argmax ‖1 − 1/ρ‖`, a finite middle set `U`, and the infinite tail controlled by
    `C(n, k) ≤ n² C(n − 2, k − 2)`, then aligns `arg(1 − 1/ρ)^n` on `S` via a self-contained Pigeonhole simultaneous
    Dirichlet approximation (`exists_ge_forall_cos_ge_half`). Conversely, on `Re ρ = 1/2`, `liTerm ρ n ≥ 0`, and if `ξ`
    has unbounded zeros then any zero with `‖ρ‖ > n` satisfies `liTerm ρ n > 0` by `geom_sum_mul`. Stage L1 proves
    unbounded zeros for any `OrderLE F 1` entire function with `F(0) ≠ 0` and unbounded `logDeriv F σ` on `σ → +∞`
    (via Hadamard's partial fractions `OrderLE.logDeriv_eq_add_tsum` and Gauss's digamma bound `re_digamma_nat_add_ge`).
  - *Xian-Jin Li's 1997 derivative formula (`LiDerivative.lean`).* Differentiating TauCeti's locally uniform Hadamard
    partial-fraction series `OrderLE.hasSumLocallyUniformlyOn_logDeriv_sub` term-by-term `k` times at `s = 1` gives
    `iteratedDeriv k (logDeriv ξ) 1 / k! = Σ_ρ m_ρ (−(−1/(1 − ρ))^{k+1})` for `k ≥ 1`; combining with
    `OrderLE.re_logDeriv_eq_add_tsum_add_tsum` at `k = 0` and the general Leibniz rule `iteratedDeriv_mul` yields
    `liCoeff ξ n = Re ((1 / (n − 1)!) · (d^n/ds^n)|_{s=1} [s^{n−1} log (ξ(s) / ξ(1))])` for both self-dual and
    conjugate-dual completions. When `ξ(1) ∈ Complex.slitPlane`, `/ ξ(1)` drops out identically because
    `deg(s^{n−1}) < n`; when `ξ` is real on `ℝ` with `0 < Re(ξ 1)`, restricting to `ℝ` gives the pure real-variable
    1997 Li formula `(1 / (n − 1)!) · (d^n/dx^n)|_{x=1} [x^{n−1} Real.log (Re (ξ x))]`.
  - *S75 equivalence tower (`LiEquivalence.lean`).* Instantiates Stage L1 (unbounded zeros), Stage L2 (multiplicity-weighted
    and distinct-zero Bombieri–Lagarias `↔`), and Stage L3 (Li's 1997 complex/real derivative `↔`) across all five S75
    families: Riemann `ζ`, Dedekind `ζ_K` for every number field `K` (including the pure real derivative formula via
    the Dirichlet class number formula `tendsto_sub_one_mul_dedekindZeta_nhdsGT`), primitive Dirichlet `L(s, χ)`
    (`χ ≠ 1`, real or complex) + global `TauCeti.GRH`, ideal class & ramified primitive ray class `L(s, ψ)`, and
    automorphic cusp completions `IsCuspCompletion`.
- **Not in Lean.** Stage BN of S80 (Beurling–Nyman `L²(0, 1)` criterion, deferred).
- **Classical link.** X.-J. Li, *J. Number Theory* 65 (1997), 325–333 (`doi:10.1006/jnth.1997.2137`);
  E. Bombieri & J. C. Lagarias, *J. Number Theory* 77 (1999), 274–287 (`doi:10.1006/jnth.1999.2392`);
  J. C. Lagarias, *Ann. Inst. Fourier* 57(5) (2007), 1689–1740 (`doi:10.5802/aif.2311`).
- **Open.** S80 Stages W and L are complete; Stage BN (Beurling–Nyman) remains deferred/optional.
- **Could parallel.** Any future `OrderLE F 1` automorphic completion gets Stages L1–L4 directly from
  `unbounded_zeros_of_unbounded_logDeriv`, `forall_re_eq_half_iff_liCoeff_pos`, and
  `liCoeff_eq_re_iteratedDeriv_pow_mul_log_div_of_one_sub{_conj}`.

### 1.236 S81: Real-space Barner–Weil for Dedekind & Dirichlet, Odlyzko–Poitou discriminant bounds, Hilbert tower finiteness, and analytic corollaries (10 Dec 2026)

- **Origin.** S81 (`s81/odlyzko-barner-corollaries`), building directly on S75's unconditional explicit formulas and S80's
  Stage W/L equivalences (`1.234`–`1.235`) together with TauCeti's `HilbertTower`, `Discriminant.Tower`,
  `EulerKronecker`, `ChowlaSelberg`, `Hadamard.Paired`, and `Prime.OneSided` modules.
- **Status.** Proved in Lean (`module` system, standard axioms `[propext, Classical.choice, Quot.sound]`, 155/155
  theorem declarations audited via `#print axioms`, 0 errors, 0 warnings, 0 lines > 100 chars):
  - `TauTrack/S75/BarnerRealSpace.lean` (1,675 lines), `TauTrack/S75/SechPositivity.lean` (2,221 lines),
    `TauTrack/S75/OdlyzkoPoitou.lean` (868 lines), `TauTrack/S75/AnalyticCorollaries.lean` (1,118 lines).
  - Key declarations:
    - Real-space Barner–Weil (`BarnerRealSpace.lean`): `barnerArchimedeanOdd{_Real}`,
      `barnerArchimedeanComplex{_Real}`, `barnerDirichletArchimedean{_eq_neg_dirichletArchSide}`,
      `barnerDedekindArchimedean{_eq_neg_dedekindArchSide}`, `barnerDirichletNonArchimedean`,
      `barnerDedekindNonArchimedean{_Real}`, `tsum_barnerDirichletNonArchimedean_eq_primeSide`,
      `tsum_barnerDedekindNonArchimedean_eq_primeSide`, **`dedekind_barnerExplicitFormula`**,
      **`dedekind_odlyzko_master_ineq`**, **`dirichlet_barnerExplicitFormula`**,
      **`dedekindERH_iff_barnerWeilPositivity{_real}`**, **`dirichletGRH_iff_barnerWeilPositivity`**,
      **`grh_iff_barnerWeilPositivity`**.
    - Critical-strip positivity & exact Odlyzko limit integrals (`SechPositivity.lean`): `odlyzkoBump`,
      `odlyzkoKernel`, `sechWeight`, **`integral_exp_div_cosh_pi`**, `integral_exp_div_cosh_pi_shift`,
      `cosh_div_cosh_eq_integral`, **`re_bilatFourier_odlyzkoKernel_nonneg`**, `integral_odlyzko_real_uncond`
      (`= 1`), `integral_odlyzko_complex_uncond` (`= −2 log 2`), `integral_odlyzko_real_erh` (`= log 2 + π/2`),
      `tendsto_barner{Real,Complex}_integral_odlyzko{Kernel,Bump}`.
    - Odlyzko–Poitou, Odlyzko–Serre, and Hilbert class field towers (`OdlyzkoPoitou.lean`):
      **`odlyzko_poitou_log_discr`**, **`odlyzko_poitou_rootDiscr`**,
      **`exists_finrank_le_of_rootDiscr_lt`**, **`exists_finrank_le_of_isTotallyReal_of_rootDiscr_lt`**,
      `twenty_lt_odlyzkoComplexConst`, `fiftysix_lt_odlyzkoRealConst`,
      **`odlyzko_serre_log_discr_of_erh`**, **`odlyzko_serre_rootDiscr_of_erh`**,
      **`exists_finrank_le_of_rootDiscr_lt_of_erh`**,
      **`exists_finrank_le_of_isTotallyReal_of_rootDiscr_lt_of_erh`**,
      `fortyone_lt_odlyzkoERHComplexConst`, `oneEightyFive_lt_odlyzkoERHRealConst`,
      `differentIdeal_eq_top_of_isUnramifiedAt`, `rootDiscr_eq_of_isUnramifiedAt`,
      **`exists_finrank_le_of_unramified_of_rootDiscr_lt`**,
      **`exists_finrank_le_of_unramified_of_isTotallyReal_of_rootDiscr_lt`**,
      `hilbertTower`, `finrank_hilbertTower_succ`, `rootDiscr_hilbertTower`,
      **`hilbertTower_terminates_of_rootDiscr_lt`**,
      **`hilbertTower_terminates_of_isTotallyReal_of_rootDiscr_lt`**,
      **`hilbertTower_terminates_of_rootDiscr_lt_of_erh`**,
      **`hilbertTower_terminates_of_isTotallyReal_of_rootDiscr_lt_of_erh`**.
    - Analytic corollaries (`AnalyticCorollaries.lean`):
      - Ihara (2006) & Chowla–Selberg: **`liCoeff_dedekindXi_one_eq`**, `liCoeff_dedekindXi_one_pos`,
        **`ihara_eulerKronecker_lower_bound`**, `liCoeff_zeta_one_eq`, `eulerMascheroniConstant_gt_log_four_pi_sub_two`,
        `eulerKroneckerConstant_eq_of_chowlaSelberg`, **`liCoeff_dedekindXi_one_eq_of_chowlaSelberg`**,
        **`chowlaSelberg_classMean_lt_one_add_eulerMascheroni`**;
      - Lagarias (1999) strong positivity: `forall_re_eq_half_of_re_logDeriv_nonneg`,
        **`riemannHypothesis_iff_re_logDeriv_xi_{pos,nonneg}`**,
        **`dedekindERH_iff_re_logDeriv_dedekindXi_{pos,nonneg}`**,
        **`dirichletGRH_iff_re_logDeriv_dirichletXi_{pos,nonneg}`**, **`grh_iff_re_logDeriv_{pos,nonneg}`**;
      - Yun–Zhang (2017, Prop. B.1) derivative positivity:
        **`zetaEntireCompletion_{real_,}iteratedDeriv_pos_of_rh`**,
        **`zetaEntireCompletion_iteratedDeriv_half_pos_of_rh`**,
        **`dedekindXi_{real_,}iteratedDeriv_pos_of_erh`**,
        **`dedekindXi_iteratedDeriv_half_{,even_}pos_of_erh`**;
      - Unconditional `Ω_±(x^{1/2 − ε})` Chebyshev oscillations:
        **`not_eventually_neg_rpow_le_primePsi_sub`**, **`frequently_primePsi_sub_lt_neg_rpow`**,
        **`not_eventually_primePsi_sub_le_rpow_of_{no_real_zero,erh}`**,
        **`not_eventually_neg_rpow_le_psi_sub`**, **`not_eventually_psi_sub_le_rpow`**,
        **`frequently_psi_sub_lt_neg_rpow`**, **`frequently_rpow_lt_psi_sub`**.
  - No named inputs.
- **Statement.**
  - *Barner real-space formulas (`BarnerRealSpace.lean`).* Extends Barner's real-space archimedean integral from
    `Γ_ℝ(s)` (`ζ`) to `Γ_ℝ(s + 1)` (odd Dirichlet characters) and `Γ_ℂ(s)` (complex places of `K`), and expresses the
    prime sides as prime-power sums over `Nat.Primes` and `HeightOneSpectrum (𝓞 K)`. Yields pure-Mathlib real-space
    Barner–Weil explicit formulas and positivity equivalences for `ζ`, every Dedekind `ζ_K`, every primitive Dirichlet
    `L(s, χ)`, and global `GRH`, plus the real master inequality `dedekind_odlyzko_master_ineq`.
  - *Odlyzko–Poitou, Odlyzko–Serre, and Hilbert towers (`SechPositivity.lean`, `OdlyzkoPoitou.lean`).* Applying
    `dedekind_odlyzko_master_ineq` to `odlyzkoKernel T x = odlyzkoBump T x / cosh(x / 2)` (whose bilateral Fourier
    transform has nonnegative real part on the entire open strip `0 < Re ρ < 1` via the `sech` contour shift and Fubini,
    with no ERH assumed) yields the sharp unconditional Odlyzko–Poitou bound
    `r₁ (log(4π) + γ + 1 − ε) + 2 r₂ (log(4π) + γ − ε) − C ≤ log |d_K|` (`≈ 60.84^{r₁/n} 22.38^{2r₂/n}`, smashing
    Minkowski's `7.39 / 5.80` bound), while `odlyzkoBump T` under `DedekindERH K` yields Odlyzko–Serre's sharp ERH bound
    (`≈ 215.33^{r₁/n} 44.76^{2r₂/n}`). Since `differentIdeal (𝓞 K) (𝓞 L) = ⊤` in any finite unramified extension keeps
    `rootDiscr L = rootDiscr K`, any number field with `rootDiscr K < 4π e^γ` (or totally real `< 4π e^{1 + γ}`, and
    `< 8π e^γ` / `< 8π e^{γ + π/2}` under ERH) has uniformly bounded unramified degree and a finite Hilbert class field
    tower terminating at a field of class number `1`.
  - *Analytic corollaries (`AnalyticCorollaries.lean`).* Combines S75's `DedekindOrigin` + `LiEquivalence` with
    TauCeti's `EulerKronecker`, `ChowlaSelberg`, `Hadamard.Paired`, and `Prime.OneSided` to prove Ihara's exact identity
    and unconditional lower bound on `γ_K` (plus the unconditional `< 1 + γ` upper bound on the Chowla–Selberg class mean
    of `log(4π Im τ |η(τ)|⁴)` for every imaginary quadratic field), Lagarias's (1999) `Re(ξ′/ξ) > 0` equivalence across
    `ζ`/`ζ_K`/Dirichlet/GRH, Yun–Zhang's (2017) strict derivative positivity on `(1/2, ∞)` and at `s = 1/2` under
    RH/ERH, and unconditional `Ω_±(x^{1/2 − ε})` oscillation of `ψ(x) − x` and `ψ_K(x) − x`.
- **Classical link.** A. M. Odlyzko, *Invent. Math.* 29 (1975), 275–286 (`doi:10.1007/BF01389854`) and
  *Acta Arith.* 29 (1976), 275–297 (`doi:10.4064/aa-29-3-275-297`); G. Poitou, *Séminaire Bourbaki* Exp. 479, LNM 567
  (1977), 136–153 (`doi:10.1007/BFb0089808`); K. Barner, *J. Reine Angew. Math.* 323 (1981), 139–152
  (`doi:10.1515/crll.1981.323.139`); J. C. Lagarias, *Acta Arith.* 89 (1999), 217–234 (`doi:10.4064/aa-89-3-217-234`);
  Y. Ihara, *Progr. Math.* 253 (2006), 407–451 (`doi:10.1007/978-0-8176-4532-8_5`); Z. Yun & W. Zhang,
  *Ann. of Math.* 186 (2017), 767–911 (`doi:10.4007/annals.2017.186.3.2`).
- **Open.** Ready for Palomar promotion as two pure-Mathlib Comparator entries (`WeilPositivityGRH` and `OdlyzkoPoitou`).

### 1.237 Uniform Kohnen–Zagier across all fundamental `D < 0` and all three 1D odd-`λ` spaces (`S₁₈`, `S₂₂`, `S₂₆`)

- **Status.** Proved in Lean (11 Dec 2026, S82; standard axioms only — `propext`, `Classical.choice`, `Quot.sound`; zero `sorry`, zero warnings, zero lines > 100 chars):
  - `TauTrack/ShimuraKohnen/GaussAllD.lean` (624 lines): `what2_zero`, `what_zero_allD`, exact quadratic Gauss sum `gaussSum_chiD` (`∑ χ_D(a) e(a/|D|) = i√|D|` for every fundamental `D < 0`), `kronDisc_eq_fundamentalDiscriminantChar`, `plusFundamental_of_isFundamentalDiscr_neg`, `muD`, `kdD_W_splitTriangularForm`.
  - `TauTrack/ShimuraKohnen/LiftZeroAllD.lean` (856 lines): unified odd-and-even `D` `(0, n)`-unfolding (`twTermD_zero_n_odd`, `twTermD_zero_n_even_zero`, `twTermD_zero_n_even_one`), `tjFD`, `iteratedDeriv_tjFD`, scaled Cauchy bound on `R = πy²/(4|D|)` (`norm_iteratedDeriv_tjFD_le`), `hMuOfD`, and `hasSum_termDensity_zero_n_allD`.
  - `TauTrack/ShimuraKohnen/LiftFourierAllD.lean` (545 lines): strip majorant & unconditional unfolding `shkLiftAllD_eq_strip`, unified `u`-integral `integral_Ico_hMuOfD_mul`, and `integral_strip_tTAllD`.
  - `TauTrack/ShimuraKohnen/LiftCuspAllD.lean` (468 lines): generic `shkCuspAllD : CuspForm 𝒮ℒ (2λ)` matching `ShimuraPlus.shimuraLift` for every fundamental `D < 0` and every `λ`, plus unconditional witnesses `shkLiftAllD_hTen_eq` (`1024√|D| c(|D|) ΔE₆`) and `shkLiftAllD_hTwelve_apply` (`−4096√|D| c(|D|) ΔE₄E₆`).
  - `TauTrack/ShimuraKohnen/AdjointAllD.lean` (1,419 lines): uniform `u`-integral picking `Δ(Q) = D²`, `PSL₂(ℤ) × Fin |D|` orbit unfolding via `Split.Classes`, generic weight `2n + 2` level-`D²` ray integral `rayFD_eq`, Birch via `gaussSum_chiD`, and generic **`adjFourierAllD_cuspForm`** (specialized to `adjFourierAllD_deltaE6`).
  - `TauTrack/ShimuraKohnen/KohnenZagierAllD.lean` (543 lines): reality of `hTen.coeff N` (`im_hTen_coeff`), **`kohnenZagierAllD`** (`c(|D|)²/⟨h, h⟩ = (8!/π⁹)|D|^{17/2} L(ΔE₆ ⊗ χ_D, 9)/⟨ΔE₆, ΔE₆⟩` unconditionally for every fundamental `D < 0`, including `c(|D|) = 0`), Waldspurger non-negativity **`L_deltaE6_chiD_nine_nonneg`**, exact vanishing **`L_deltaE6_chiD_nine_pos_iff`**, and Petersson-free rational ratio **`L_deltaE6_chiD_nine_div_neg_three`**.
  - `TauTrack/ShimuraKohnen/PoincareWeightK.lean` (1,679 lines) & `KohnenZagierWeightK.lean` (1,064 lines): general weight-`2m` (`m ≥ 5`) Jacobi Poincaré series `pjPlusK`, `PlusPairK`, `KDatum.adjPairK`, **`kohnenZagierWeightK_of_finrank_eq_one`**, instantiated unconditionally across every fundamental `D < 0` for **weight 22** (`ΔE₄E₆`, `φ_{12,1}`, `hTwelve`: **`kohnenZagierTwelveAllD`**, `L_deltaE10_chiD_eleven_{nonneg, pos_iff, div_neg_three}`) AND **weight 26** (`ΔE₄²E₆`, `φ_{14,1} = E₄ φ_{10,1}`, `hFourteen`: **`kohnenZagierFourteenAllD`**, `L_deltaE14_chiD_thirteen_{nonneg, pos_iff, div_neg_three}`).
  - No named inputs.
- **Statement.** Completes Kohnen–Zagier's central-value formula across **every** negative fundamental discriminant `D < 0` for **all three** one-dimensional odd-`λ` level-one cusp spaces (`S₁₈`, `S₂₂`, `S₂₆`), linking the three genus-2 Igusa/Maass cusp eigenforms (`χ₁₀`, `χ₁₂`, `χ₁₄`) and their index-1 Jacobi seeds (`φ_{10,1}`, `φ_{12,1}`, `φ_{14,1}`) to central twisted `L`-values via one unified weight-`2m` theta-lift / Poincaré-pairing machine.
- **Classical link.** W. Kohnen & D. Zagier, *Invent. Math.* 64 (1981), 175–198 (`doi:10.1007/BF01389166`); W. Kohnen, *Math. Ann.* 271 (1985), 237–268 (`doi:10.1007/BF01455989`); J.-L. Waldspurger, *J. Math. Pures Appl.* 60 (1981), 375–484.
- **Open.** Even `λ` (`D > 0`, weights 12, 16, 20); higher level `N` (Gross–Kohnen–Zagier, Tunnell); Palomar promotion of `KohnenZagierAllD` / `KohnenZagierWeightK`.

### 1.238 Complete 2-descent for `E^{(−7)}/ℚ` and Mordell–Weil structure `11a1(ℚ(√−7)) ≅ ℤ ⊕ ℤ/5`

- **Status.** Proved in Lean (11 Dec 2026, S82; standard axioms only; zero `sorry`, zero warnings, zero lines > 100 chars):
  - `TauTrack/Index11/Descent/Model.lean` (254 lines): cubic-field model `W7`, `S154`, `range_μ_W7_le`, `betaA`.
  - `TauTrack/Index11/Descent/Obstruction.lean` (1,125 lines): all 6 integer descents plus `𝒪₂`/`𝒪₇` valuation-clearing local obstructions excluding `[η]`, `[κ]` at `v = 2` and `[ηκ]` at `v = 7` (both point and 2-torsion branches) from `W7.toAffine.selmerGroup₂ (𝓞 ℚ) Loc` for arbitrary `Loc`.
  - `TauTrack/Index11/Descent/Count.lean` (964 lines): `selmerGroup₂_W7_le`, linear units and cofactors, `#A(S154, 2) ≤ 128`, norm-signature map giving `#H ≤ 8`, and `card_le_two_of_cosets`.
  - `TauTrack/Index11/Descent/Rank.lean` (343 lines): **`card_selmerGroup₂_W7_eq_two`**, **`finrank_twistModel_neg7_eq_one`**, **`nonempty_addEquiv_twistModel_neg7`** (`E^{(−7)}(ℚ) ≃+ ℤ`), **`sha_twistModel_neg7_two_eq_bot`** (`Ш(E^{(−7)}/ℚ)[2] = 0`), **`finrank_curve11a1_QSqrtNegSeven_eq_one`**, and **`nonempty_addEquiv_curve11a1_QSqrtNegSeven`** (`11a1(ℚ(√−7)) ≃+ ℤ × ZMod 5`).
  - No named inputs.
- **Statement.** Proves unconditionally `#Sel₂(E^{(−7)}/ℚ) = 2`, `E^{(−7)}(ℚ) ≅ ℤ`, `Ш(E^{(−7)}/ℚ)[2] = 0`, `rank 11a1(ℚ(√−7)) = 1`, and `11a1(ℚ(√−7)) ≅ ℤ ⊕ ℤ/5` without invoking Kolyvagin's theorem.
- **Classical link.** Complete 2-descent via a cubic number field (`ℚ(β)`, `β³ − 2β² + 2 = 0`, disc `−44`); J. H. Silverman, *The Arithmetic of Elliptic Curves*, Ch. X.
- **Open.** Explicit canonical height bound for all-`p` Heegner index saturation.

### 1.239 Kolyvagin's Theorem K1 over genuine ring class towers, descent to `ℚ`, and `11a1`/`37a1` instantiations

- **Status.** Proved in Lean (11 Dec 2026, S82; standard axioms only; zero `sorry`, zero warnings, zero lines > 100 chars):
  - `TauTrack/Kolyvagin/RingClassDihedral.lean` (1,777 lines): generalized dihedrality of `ringClassFieldOf K f` (`conjGal_mem_fixingSubgroup_ringClassFieldOf`, `res_conjGal_ringClassFieldOf` via Chebotarev + `Pic O_f`), compatible relative Galois generators `ringClassGen` (`abelianGalProj_ringClassGen`, `closure_ringClassGen_eq_ker`, `exists_mem_inertia_res_eq_ringClassGen`), arbitrary-class-number transversals `ringClassTransversal`, and automatic divisibility `dvd_prime_add_one_and_trace_of_kolyvaginPlace` (`p ∣ ℓ + 1` and `p ∣ a_ℓ`).
  - `TauTrack/Kolyvagin/Main.lean` (2,736 lines): clean arithmetic interface `RingClassHeegnerPoints` over `K[s] = ringClassFieldOf K (kolyvaginConductor s)` (arbitrary class number `h(K)`), **`kolyvagin_selmer_eq_span`**, **`kolyvagin_rank_and_sha_over_K`** (`rank E(K) = 1 ∧ Ш(E/K)[p] = 0`), descent to `ℚ` via `explicitRes1_injective_of_coprime` for both signs (**`kolyvagin_over_rat_of_sign_neg_one`**: `rank E(ℚ) = 0 ∧ Ш(E/ℚ)[p] = 0`; **`kolyvagin_over_rat_of_sign_one`**: `rank E(ℚ) = 1 ∧ Ш(E/ℚ)[p] = 0`), and concrete instantiations with `(h1), (h2), (h3), (h5)` all discharged:
    - **`11a1`**: `kolyvagin_11a1_of_heegnerPoints` (all odd `p ≠ 5, 11` inert in `K` with `11` split), plus `sha_11a1_{three,seven,thirteen,seventeen,nineteen}_eq_bot_of_heegnerPoints`;
    - **`37a1`**: `kolyvagin_37a1_of_heegnerPoints` (all odd `p ≠ 19, 37`), plus `rank_and_sha_37a1_three_of_heegnerPoints` (`p = 3` over `ℚ(√−7)` with `(0, 0) ∉ 3·37a1(ℚ(√−7))` proved unconditionally).
  - Named input: `RingClassHeegnerPoints` (H2 — genuine Heegner points `y_n ∈ E(K[n])` on `X₀(N)` satisfying (S2)–(S5)).
- **Statement.** Assembles the entire Kolyvagin Euler-system machine (Layers A + B, Chebotarev, ring class tower, generalized dihedrality, `E(K[s])[p] = 0`, surjective `ρ̄_p`, local torsion vanishing, and index-2 Galois descent to `ℚ`) into complete theorem statements over `K` and `ℚ`, instantiated concretely for `11a1` and `37a1`.
- **Classical link.** V. A. Kolyvagin, *Euler Systems*, Progr. Math. 87 (1990), 435–483; B. H. Gross, *Kolyvagin's work on modular elliptic curves*, LMS Lecture Note Ser. 153 (1991), 235–256.
- **Open.** H2 for `37a1` (H2 for `11a1` is now complete in 1.240).

### 1.240 Unconditional Heegner-point Euler system (H2) on `X₀(11)` and unconditional `Ш(11a1/ℚ)[p] = 0` (`p = 3, 7, 13, 17, 19`)

- **Status.** Proved in Lean (11 Dec 2026, S83; standard axioms only — `propext`, `Classical.choice`, `Quot.sound`; zero `sorry`, zero warnings, zero lines > 100 chars; 7 files, 17,309 lines):
  - `TauTrack/Heegner/AlgebraicEndomorphism.lean` (1,052 lines): arbitrary-index overlattice Weierstrass/Vélu formulas (`weierstrassP_overlattice`, `derivWeierstrassP_overlattice`, `veluCurve_overlatticeSubgroup`, `overlatticeIsogeny`), full algebraic–analytic endomorphism isomorphism (**`algEndEquiv : L.lattice.leftOrder ≃+* Hom E_L E_L`**, **`endRingEquivLeftOrder`** via Vélu exhaustion), Galois invariance of `hilbertClassPolynomial`, and **`hilbertClassPolynomialInt : ℤ[X]`** (monic, squarefree, separable over `ℚ`).
  - `TauTrack/Heegner/ModularPolynomialKronecker.lean` (1,943 lines): bivariate modular polynomial **`modularPoly p : ℤ[X][X]`** (monic of degree `p + 1`, symmetric `modularPoly_symm`), exact evaluation at `j(τ)` (`modularPoly_map_eval_j`, `modularPoly_eval_eq_zero_iff`), **`modularPoly_map_zmod`** / **`evalModularPolyRing_charP`** (Kronecker congruence `Φ_p(X, Y) ≡ (Y − X^p)(Y^p − X) (mod p)` via cyclotomic descent `AdjoinRoot (∑ X^i) →+* ZMod p`), and `PeriodPair` index-`p` isogeny corollaries.
  - `TauTrack/Heegner/MainTheoremCM.lean` (2,735 lines): pure 15-line group-theoretic **`abelian_action_sign_rigidity`**, conductor-lowering uniqueness `conductor_lower_unique_of_inert`, **Level-1 First Main Theorem of Complex Multiplication** for every imaginary quadratic order `O_f = intAddMulOrder K f` (**`splittingField_hilbertClassPolynomialInt_eq_ringClassFieldOf`**, **`adjoin_jRCF_eq_top`** : `K(j(O_f)) = ringClassFieldOf K f` via Chebotarev/Dirichlet density, **`ringClassArtinEquiv_jRCF`** : global-sign Artin reciprocity with zero DVR isogeny reduction), and sign stability across levels (**`sign_eq_of_inert_mul`**, **`ringClassArtinEquiv_jRCF_with_upper_sign`**).
  - `TauTrack/Heegner/Level11JMap.lean` (1,600 lines): exact integer polynomials `U11, V11 : ℤ[X]` (`deg 11, lc 743` and `deg 10, lc −1`) giving `J1 (X τ) (Y τ) = j τ` (`J1_XY_eq_j`) and `J2 (point11C τ) = j (11τ)` (`J2_XY_eq_j_eleven`) on `11a1` (`curve11a2`), exact degree-12 fiber bound (**`card_fiber_J1_le_twelve`**), universal integrality (**`isIntegral_XY_of_isIntegral_J1`**, **`valuation_XY_le_one_of_J1`**), Fricke involution `point11C_w11 : point11C (w11 τ) = T11 − point11C τ` (`T11 = (16, −61)`, `5 • T11 = 0`), Hecke Eichler-integral identity (**`sum_point11C_primitiveReps`**), and complex conjugation (`point11C_negConj`).
  - `TauTrack/Heegner/Level11Neg8.lean` (300 lines): exact base Heegner point for `D = −8` (`τ_{-8} = (−3 + i√2)/11` maps to `(−3 + i√2, 3 + 3i√2)` on `11a1`, via `γ = S T³` and degree-2/3 univariate Bézout cofactors).
  - `TauTrack/Heegner/Level11Kronecker.lean` (3,513 lines): Level-11 Hecke polynomials **`psiX`**, **`psiY`** in `ℤ[1/30][X, Y][T]` (closing the Weierstrass gap at `∞` via trace from `Γ₀(11)` to `M₂(SL₂(ℤ)) = 0` + `S₂(Γ₀(11)) = ℂ·g`), vanishing at all Hecke translates (`evalPsi_psiX_hecke_eq_zero`, `evalPsi_psiY_hecke_eq_zero`), and unconditional Kronecker congruences modulo every prime `ℓ ≥ 13` (**`evalPsi_psiX_charP`**, **`evalPsi_psiY_charP`**).
  - `TauTrack/Heegner/Level11HeegnerSystem.lean` (6,166 lines): 12-point fiber uniqueness for `f ≥ 13` (`|D_0| f² > 484`), discharging all five `RingClassHeegnerPoints` axioms `(S1)–(S5)` uniformly over `badPrimes11 = {2, 3, 5, 7, 11}` (`heegnerPoints_11a1_Kneg7`, `heegnerPoints_11a1_Kneg2`), yielding generic unconditional **`kolyvagin_11a1_Kneg7_unconditional`** / **`kolyvagin_11a1_Kneg2_unconditional`** and completely unconditional **`sha_11a1_three_eq_bot`**, **`sha_11a1_seven_eq_bot`**, **`sha_11a1_thirteen_eq_bot`**, **`sha_11a1_seventeen_eq_bot`**, and **`sha_11a1_nineteen_eq_bot`** (`rank 11a1(ℚ) = 0 ∧ Ш(11a1/ℚ)[p] = 0`).
  - No named inputs.
- **Statement.** Constructs the genuine Heegner-point Euler system `(y_n ∈ 11a1(K[n]))` over ring class towers of `ℚ(√−7)` and `ℚ(√−2)` directly from our `Level11Identities` `J₁/J₂` map, Level-1 Complex Multiplication, and Level-11 smooth-coordinate Kronecker congruences, discharging H2 in `Kolyvagin/Main.lean` and proving unconditionally `Ш(11a1/ℚ)[p] = 0` for `p ∈ {3, 7, 13, 17, 19}` (combined with `p = 2` and `p = 5` already proved, `Ш(11a1/ℚ)[p] = 0` holds unconditionally for every prime `p ≤ 19` except `11`).
- **Update (14 Dec 2026).** Superseded in scope by 1.256: `Ш(11a1/ℚ)[p] = 0` at every prime inert in `ℚ(√−7)` or `ℚ(√−2)` (`Index11/ShaInert.lean`), and the Heegner points are divisible by no `n ≥ 3` (`Index11/AllPrimes.lean`).
- **Classical link.** M. Deuring / G. Shimura / D. A. Cox (*Primes of the Form x² + ny²*, §11) for Level-1 Complex Multiplication and Kronecker congruences; B. H. Gross (*Kolyvagin's work on modular elliptic curves*, 1991) and V. A. Kolyvagin (*Euler Systems*, 1990) for Heegner points and finiteness of `Ш(E/ℚ)`.
- **Open.** Palomar promotion of `MainTheoremCM` and `Sha11a1Unconditional`; extending H2 to `37a1` (analytic rank 1); central-value bridge at level `N` (Tunnell / Gross–Kohnen–Zagier).

### 1.241 Uniform Kohnen–Zagier for all fundamental `D > 0` (`S₁₂ = ℂΔ`, `S₁₆ = ℂΔE₄`, `S₂₀ = ℂΔE₄²`) and unconditional positivity `L(Δ, 2), L(Δ, 4), L(Δ, 6) > 0`

- **Status.** Proved in Lean (11 Dec 2026, S84; standard axioms only — `propext`, `Classical.choice`, `Quot.sound`; zero `sorry`, zero warnings; 12 files, 12,987 lines):
  - `TauTrack/ShimuraKohnen/PosPlusSpace.lean` (2,622 lines): `PosPlusCuspForm lam` (`posRep 1` half-integral-weight plus-space cusp forms), `plusPetPos`, `plusInnerPos`, explicit integer generators `hSix` (`λ = 6`), `hEight` (`λ = 8`), `hTenPos` (`λ = 10`) with `coeff 1 = 1` and real coefficients, 6-line `dim = 1` proofs via `pairDual` against `compTen`/`compTwelve` (`eq_smul_hSix`, `eq_smul_hEight`, `eq_smul_hTenPos`, `finrank_posPlusCuspForm_{six,eight,ten} = 1`), and 1D level-one witnesses `deltaForm`, `deltaE4Form`, `deltaE4SqForm`.
  - `TauTrack/ShimuraKohnen/TwistPosAllD.lean` (2,688 lines): canonical prime-discriminant factorization `PosFundData` & `kdDPos : KDatumPos` for EVERY positive fundamental discriminant `D > 0` (**including `D = 1`**), zero new `decide` tables (`what2_fourier_pos` / `what2_zero_pos` reduced via `v₂ ↦ −v₂` to `TwistLocal` / `GaussAllD`), exact `a = 0` evaluation `what_zero_pos` (`[4D ∣ b² − Dμ] χ_D(n) √D`), exact positive Gauss sum **`gaussSum_chiD_pos = +√D`**, and `kdDPos_W_splitTriangularForm`.
  - `TauTrack/ShimuraKohnen/AdjointPosAllD.lean` (2,418 lines): `KDatumPos.shkLiftPos`, `KDatumPos.adjMuPos`, `S`/`T` laws, `exists_adjMuPos_decay` (valid at `D = 1` without `zero_sum`), `lift_adjoint_pos`, `L_twistOne_chiD_one`, `bAdjPos`, and **`adjFourierPosAllD_cuspForm`** / `adjFourierPosAllD_cuspForm_one` (all `j ≥ 1`, all fundamental `D > 0` incl. `D = 1`).
  - `TauTrack/ShimuraKohnen/PoincarePos.lean` (1,783 lines): half-integral-weight `posRep 1` Poincaré series `poincarePos` for even `λ ≥ 4`, `D ≡ 0, 1 (mod 4)`, `PosPlusPair`, general non-holomorphic unfolding `integral_fdo_poincarePos_pair_Ioo`, reproducing property `plusInnerPos_poincarePos`, and 1D specializations `poincarePos_eq_smul_{hSix,hEight,hTenPos}`.
  - `TauTrack/ShimuraKohnen/{LiftDefsPosAllD, HMuPosAllD, LiftCRPosAllD, LiftUnfoldPosAllD, LiftZeroPosAllD, LiftFourierPosAllD, LiftPosAllD}.lean` (7 files, 2,526 lines): uniform positive-`D` theta lift unfolding (`liftCDPos t lam = 2√t (2i)^λ`), Cauchy–Riemann elimination of the `D = 1` `(0, 0)`-term `c₀ y^{1−λ}` at `z = 2i` (`eq_zero_of_holomorphic_rel`), cuspidality **`shkCuspPosAllD`**, and unconditional 1D witnesses **`shkLiftPos_hSix_eq`** (`−128√D c(D) Δ`), **`shkLiftPos_hEight_eq`** (`512√D c(D) ΔE₄`), and **`shkLiftPos_hTenPos_eq`** (`−2048√D c(D) ΔE₄²`).
  - `TauTrack/ShimuraKohnen/KohnenZagierPosAllD.lean` (950 lines): normalized Kohnen–Zagier Petersson norm `plusPetPosNorm H = 4^{−(λ+1/2)} plusPetPos H`, generic 1D theorem **`kohnenZagierPosAllD_of_dim_one`**, concrete **`kohnenZagierDeltaAllD`** (`Δ`, `S₁₂`), **`kohnenZagierDeltaE4AllD`** (`ΔE₄`, `S₁₆`), **`kohnenZagierDeltaE4SqAllD`** (`ΔE₄²`, `S₂₀`), Waldspurger non-negativity & exact vanishing, exact integer-square ratios normalized at `D = 1` (`L_delta_chiD_six_div_one`, `L_deltaE4_chiD_eight_div_one`, `L_deltaE4Sq_chiD_ten_div_one`), untwisted positivity (`L_deltaE4_eight_pos`, `L_deltaE4Sq_ten_pos`), and via `TauTrack.Cohomology.DeltaLValues`: **`L_delta_six_pos`**, **`L_delta_four_pos`**, and **`L_delta_two_pos`** (and `≠ 0`), unconditionally closing the non-vanishing caveat on `RamanujanLValues`.
  - No named inputs.
- **Statement.** Proves Kohnen–Zagier (1981, Theorem 1) unconditionally across EVERY positive fundamental discriminant `D > 0` (including `D = 1`) for all three even-`λ` 1D level-one cusp spaces (`S₁₂`, `S₁₆`, `S₂₀`), completing **all six** one-dimensional level-one cusp spaces (`S₁₂, S₁₆, S₁₈, S₂₀, S₂₂, S₂₆` together with 1.237), and proves unconditionally that Ramanujan's critical `L`-values `L(Δ, 2), L(Δ, 4), L(Δ, 6)` are strictly positive real numbers.
- **Classical link.** W. Kohnen & D. Zagier, *Values of L-series of modular forms at the center of the critical strip*, Invent. Math. 64 (1981), 175–198, Theorem 1; Y. I. Manin (1973) / `DeltaLValues` for the period ratios `L(Δ, 6) = (π⁴/18) L(Δ, 2)` and `L(Δ, 4) = (25π²/72) L(Δ, 2)`.
- **Open.** Palomar promotion of `KohnenZagierDeltaAllD` (and `L_delta_{two,four,six}_pos`) alongside `KohnenZagierAllD`; extending the theta lift to higher level `N`.

### 1.242 Uniform analytic Gross–Rankin–Selberg central-value formula at `s = 1` and level-32 Pizer quaternions for Tunnell (`n ≡ 3 mod 8`)

- **Status.** Proved in Lean (11 Dec 2026, S84; standard axioms only — `propext`, `Classical.choice`, `Quot.sound`; zero `sorry`, zero warnings; 2 files, 6,217 lines):
  - `TauTrack/GrossZagier/TunnellQuaternions.lean` (2,019 lines): inside `B₂ = (−1, −1)` and the Hurwitz order `𝒪_H`, constructs the 2-class Pizer order `R₁ = ℤ⟨1, ω, 4i, 4j⟩` (`#R₁ˣ = 6`), its conjugate `R₂` via `g = 1 + 2k` (`#R₂ˣ = 2`), and connecting ideal `I₁₂ = gR₁ + 4𝒪_H` (`rightIdealOf_two_classes`, `mass_R1_R2 = 2/3`); solves the level-32 Brandt basis problem via Sturm bound (`theta_relation32 : 3θ₂ = θ₁ + 2θ₁₂`, **`form32_eq : (θ₁ − θ₁₂)/6 = eta32FormGamma0`**, **`eis32_eq : θ₁/6 + θ₁₂/2 = eis32Explicit`**); proves the exact `ℤ³` bijection **`coeff_tunnellSeries_one_eq_emb_sub : (tunnellSeries 1).coeff n = e₁(n) − e₂(n)`** for EVERY `n ≡ 3 (mod 8)` and **`grossTheta32_tunnell`** (`eta32FormGamma0` coeff `u² · c_n² / 16`).
  - `TauTrack/GrossZagier/RankinSelbergOne.lean` (4,198 lines): general Petersson pairing `peterssonInnerCosetsMF` on `(CuspForm, ModularForm)`, adjointness of `traceMF`, Hecke-orthogonality `peterssonInnerCosetsMF_Gamma0_eq_zero_of_hecke_ne`, holomorphic specialization of `S69/TwistFE` at `s = 1` (**`holomorphic_twistFE_at_one`**), global Fubini & analytic continuation of `rsLambda` to `s = 1` (**`rsLambda_at_one`**), uniform Euler product matching at EVERY prime including bad primes `p ∣ N` and `p ∣ |D|` (**`rankinSelberg_eulerProduct_eq`**), and the headline theorem **`petersson_trace_eq_central_L_product`**: for EVERY level `N ≥ 1`, EVERY negative fundamental discriminant `D < 0`, and EVERY normalized weight-2 Hecke eigenform `f ∈ S₂(Γ₀(N))` with real Fourier coefficients,
    `⟪f, tr_{N|D| → N}(Θ_K · E₁^{(N, D)})⟫_{Γ₀(N)} = (N / (8π²)) √|D| · L(f, 1) · L(f ⊗ χ_D, 1)`.
  - No named inputs.
- **Statement.** Establishes both the exact level-32 Pizer quaternionic dictionary for Tunnell's weight-`3/2` coefficients (`n ≡ 3 mod 8`) and the complete, level-general analytic Rankin–Selberg half of Gross's (1987) definite formula at `s = 1`.
- **Classical link.** B. H. Gross, *Heights and special values of L-series*, CMS Conf. Proc. 7 (1987), §§6–8 & Prop. 11.2; A. Pizer (1976); J. B. Tunnell, *Invent. Math.* 72 (1983).
- **Open.** Closed unconditionally in S85 (`1.243–1.244`).

### 1.243 Gross Prop. 8.3 global trace (`GrossTraceAllD`) and Prop. 6.4 quaternionic height-pairing forms at levels `32`, `11`, and `37`

- **Status.** Proved in Lean (12 Dec 2026, S85; standard axioms only — `propext`, `Classical.choice`, `Quot.sound`; zero `sorry`, zero warnings; 7 files, 53,336 lines):
  - `TauTrack/GrossZagier/GrossGenus.lean` (1,103 lines): prime-discriminant factorization `primeDiscrsOf`, genus theta coefficients `rGenus D₁ D₂`, Dirichlet class number formula `h(K)/w(K) = -B_{1, χ_D}/2`, and genus character orthogonal decomposition over `Cl(K)`.
  - `TauTrack/GrossZagier/GrossTraceLocal.lean` (2,308 lines): `SL(2, ZMod |D|)` conjugation `conjN`, local character-weighted Kloosterman/Gauss trace sums `localTraceSum`, divisor convolution identity `sum_divisors_localTraceSum_eq_grossTraceInterior`, and complete target series `grossTraceRHS N hD_fund m`.
  - `TauTrack/GrossZagier/GrossTraceAllD.lean` (2,357 lines): `Γ₀(N|D|) \ Γ₀(N)` Borel quotient averaging `sum_gamma0_quotient_eq_avg_SL2ZMod`, slash transformation of `Θ_K(z) · Θ_K(Nz)` via TauCeti's weight-1 Eisenstein `SL(2, ℤ)` action, headline global trace theorem **`qExpansion_traceMF_thetaKProd_coeff`** (`[q^m] tr_{N|D|→N}(Θ_K · V_N Θ_K) = grossTraceRHS N hD_fund m` for every `N ≥ 1` and fundamental `D < 0` with `gcd(N, |D|) = 1` and `χ_D(N) = -1`), and `E_{1,N,D}` trace decompositions **`traceMF_thetaKE1Prod_eq_prime`** and **`traceMF_thetaKE1Prod_eq_32`**.
  - `TauTrack/GrossZagier/GrossProjections.lean` (1,090 lines): Petersson strict positivity `peterssonInnerCosetsMF_self_pos`, `IsWeightTwoHeckeSeq` and real Fourier coefficients for `eta11Form`, `eta32FormGamma0`, and `cusp37b`, Eisenstein orthogonality `peterssonInnerCosetsMF_{eta11_eis11, cusp37b_eis37, eta32_eis32}`, and level-16 oldspace orthogonality **`peterssonInnerCosetsMF_eta32_M2_16_eq_zero`** (`⟨f₃₂, g|_{Γ₀(32)}⟩ = 0` for every `g ∈ M₂(Γ₀(16))`).
  - `TauTrack/GrossZagier/GrossHeightTunnell.lean` (11,893 lines): Gross Prop. 6.4 for `B₂ = (−1, −1)` and Pizer's level-32 orders `(R₁, R₂, I₁₂)` across ALL squarefree `n ≡ 3 (mod 8)` — `r3_eq_four_mul_e1_add_three_e2`, free transitive `Cl(K)`-action `clK_equiv_X`, Atkin–Lehner `WAL`, local ramified-prime gluing and sign-flip bijection, proving **`coeff32_grossTheta32_eq_grossTraceRHS`**.
  - `TauTrack/GrossZagier/GrossHeightPrime.lean` (17,401 lines): Hasse–Minkowski embeddings `exists_pure_im_nrd_eq_B11` & `exists_pure_im_nrd_eq_B37`, Minkowski geometry-of-numbers bound `leftIdeal_O1_two_classes` (`h(B₁₁) = 2`), free transitive `Cl(K)`-action, local mod-2/mod-4 & odd-prime gluing, proving **`coeff11_grossTheta11_eq_grossTraceRHS`** for ALL fundamental `D < 0` with `χ_D(11) = -1`.
  - `TauTrack/GrossZagier/GrossHeight37.lean` (17,184 lines): Minkowski bound `leftIdeal_R1_three_classes` (`h(B₃₇) = 3` across `(R₁, R₂, R₃)`), norm-37 Atkin–Lehner ideal `j₃₇`, free transitive `Cl(K)`-action on `X37 D`, local gluing at all odd and even prime discriminants (`-4`, `±8`), proving **`coeff37_grossTheta_eq_grossTraceRHS`** for ALL fundamental `D < 0` with `χ_D(37) = -1`.
  - No named inputs.
- **Statement.** Formalizes both analytic/modular (Prop. 8.3) and arithmetic/quaternionic (Prop. 6.4) halves of Gross (1987) unconditionally for all negative fundamental discriminants at levels `32` (`n ≡ 3 mod 8`), `11`, and `37`.
- **Classical link.** B. H. Gross, *Heights and special values of L-series*, CMS Conf. Proc. 7 (1987), Propositions 6.4 & 8.3; M. Eichler (1955); A. Pizer (1976).
- **Open.** Extending Prop. 6.4 to general Eichler orders of arbitrary squarefree/prime level `N`.

### 1.244 Unconditional Tunnell–Waldspurger (`n ≡ 3 mod 8`) and Gross's definite central `L`-value formulas for `11a1` and `37b1`

- **Status.** Proved in Lean (12 Dec 2026, S85; standard axioms only — `propext`, `Classical.choice`, `Quot.sound`; zero `sorry`, zero warnings; 2 files, 769 lines):
  - `TauTrack/GrossZagier/TunnellWaldspurger.lean` (295 lines): `traceMF_thetaKProd_eq_grossTheta32`, headline **`tunnell_waldspurger_mod8_eq_3`** (`√n · L(f₃₂, 1) · L(f₃₂ ⊗ χ_{-n}, 1) = (π² / 2) · ⟨f₃₂, f₃₂⟩ · ((tunnellSeries 1).coeff n)²` for every squarefree `n ≡ 3 mod 8`), unconditional **`L_eta32_one_ne_zero`** (`L(f₃₂, 1) ≠ 0` via `c₃ = 2`), exact vanishing equivalence **`L_twist_eta32_one_eq_zero_iff`** (`L(f₃₂ ⊗ χ_{-n}, 1) = 0 ↔ (tunnellSeries 1).coeff n = 0`), basepoint-normalized rational ratio **`L_twist_eta32_ratio_eq`**, and elliptic-curve coefficient bridge **`qExpansion_twistChiD_eta32_eq_E32Q_LFunction`** (`Modularity32All.modularity_32a`).
  - `TauTrack/GrossZagier/GrossDefiniteFormula.lean` (474 lines):
    - Level `11` (`11a1`, `eta11Form`): `traceMF_thetaKProd_eq_grossTheta11`, headline **`gross_definite_formula_11`** (`√|D| · L(f₁₁, 1) · L(f₁₁ ⊗ χ_D, 1) = (2π² / 5) · ⟨f₁₁, f₁₁⟩ · (grossM11 D)²` for every fundamental `D < 0` with `χ_D(11) = -1`), **`L_eta11_one_ne_zero`**, **`L_twist_eta11_one_eq_zero_iff`**, and **`L_twist_eta11_ratio_eq`** (at `D = -3`).
    - Level `37` (`37b1`, `cusp37b`): `traceMF_thetaKProd_eq_grossTheta37`, headline **`gross_definite_formula_37b`** (`√|D| · L(f₃₇b, 1) · L(f₃₇b ⊗ χ_D, 1) = (4π² / 3) · ⟨f₃₇b, f₃₇b⟩ · (grossM D)²` for every fundamental `D < 0` with `χ_D(37) = -1`), **`L_cusp37b_one_ne_zero`**, **`L_twist_cusp37b_one_eq_zero_iff`**, and **`L_twist_cusp37b_ratio_eq`** (at `D = -8`).
  - No named inputs.
- **Statement.** Proves Tunnell's (1983) / Waldspurger's (1981) central `L`-value theorem for `E₃₂ : y² = x³ − x` across all squarefree `n ≡ 3 (mod 8)` and Gross's (1987) definite central `L`-value formulas for `11a1` and `37b1` across all inert negative fundamental discriminants `D < 0`, unconditionally on standard Lean axioms.
- **Classical link.** J. B. Tunnell, *A classical Diophantine problem and modular forms of weight 3/2*, Invent. Math. 72 (1983), 323–334; J.-L. Waldspurger, *J. Math. Pures Appl.* 60 (1981), 375–484; B. H. Gross, *Heights and special values of L-series*, CMS Conf. Proc. 7 (1987), Corollary 11.3.
- **Open.** Even congruent numbers and `n ≡ 1, 5, 7 (mod 8)` companions for Tunnell's congruent-number criterion (Update 15 Dec 2026: every squarefree `n`, 1.285); Palomar promotion of `TunnellWaldspurger` and `GrossDefiniteFormula`; full Gross–Zagier derivative formula at `s = 1` for `37a1`.

### 1.245 Cauchy–Dirichlet unification: all-`m` quaternionic `BrandtSystem` (`N = 11, 32, 37`), Witt Rankin–Selberg, `S57(g)` square-class ray module, and Kohnen–Zagier for all non-fundamental discriminants `|D| m²`

- **Status.** Proved in Lean (12 Dec 2026, S86; standard axioms only — `propext`, `Classical.choice`, `Quot.sound`; zero `sorry`, zero warnings; 2 files, 4,578 lines):
  - `TauTrack/GrossZagier/QuaternionBrandtSystem.lean` (3,036 lines):
    - Discharges both explicit caveats in `TauTrack/CauchyDirichlet/Brandt.lean`: constructs `ℤ`-linear reduced-norm isometries `gram{1,2,12}QuatEquiv`, `gram{R1,R2,I12}QuatEquiv`, and `gram{A,C,B,D}QuatEquiv*` from the quaternary Gram lattices at levels `11`, `32`, and `37` onto genuine quaternion orders and connecting bimodules `(O₁, O₂, I₁₂) ⊂ B₁₁`, `(R₁, R₂, I₁₂) ⊂ B₂`, and `(R₁, R₂, R₃, I₁₂, I₁₃, I₂₃) ⊂ B₃₇`.
    - Builds integer `CauchyDirichlet.BrandtSystem` instances `brandtTheta11` (`mass = 5/6`), `brandtTheta32` (`mass = 4/3`), and `brandtTheta37` (`mass = 3`, `brandtTheta37_entry_eq_quatCount`) for **all** `m : ℕ`, proves coprime multiplicativity, prime-power Hecke recursion, and the operator-valued Bell identity **`brandtTheta{11,32,37}_bell_mul`** (`(1 − B_p X + p X²) · bellOf (e ↦ B(p^e)) = 1` for every `p ∤ N`).
    - Proves Atkin–Lehner `j₃₇`-conjugacy between the trace-zero ternary lattices `R₂⁰` and `R₃⁰` at level `37`, establishing **`grossTernaryTheta37_one_eq_two`** (`θ_{R₂⁰} = θ_{R₃⁰}`) and **`gross37a1_ternaryTheta_vanishes`** / **`gross37a1_ternaryThetaFun_vanishes`** (explaining why `37a1` vanishes in genus 1 and is born at genus 2).
  - `TauTrack/ShimuraKohnen/SquareClassAllD.lean` (1,542 lines):
    - Unifies `CauchyDirichlet/Witt.lean` (`wittSeries_rankinSelberg`) with S84's analytic Rankin–Selberg Euler factors: **`rankinSelberg_unramified_localFactor_eq_witt`** and level `11`/`32`/`37` specializations **`wittSeries_rankinSelberg_{eta11Form, eta32FormGamma0, cusp37b}`**.
    - **Closes `ROADMAP.md` `S57(g)`**: defines the Möbius-twisted Dirichlet inverse `chiDTwistInvAF D hD lam` (`d ↦ μ(d) χ_D(d) d^{λ−1}`) with **`chiDTwistAF_mul_chiDTwistInvAF`**, the multiplicative square-class ray factor `kzRayFactor D hD lam aF := chiDTwistInvAF * aF`, its Bell rational function **`heckePoly_mul_bell_kzRayFactor`**, its virtual Witt vector `kzRayWittVec` (**`wittSeries_kzRayWittVec_mul_bell`**), and proves `c(|D| m²) = c(|D|) · kzRayFactor D hD λ a_F m` across all six 1D level-one plus-cusp spaces (`hSix`, `hEight`, `hTenPos`, `hTen`, `hTwelve`, `hFourteen`).
    - **Kohnen–Zagier (1981, Corollary 1) for ALL non-fundamental discriminants `|D| m²` (`m ≥ 1`)** across all six 1D level-one cusp spaces (`S₁₂ = ℂΔ`, `S₁₆ = ℂΔE₄`, `S₂₀ = ℂΔE₄²` for `D > 0` incl. `D = 1`; `S₁₈ = ℂΔE₆`, `S₂₂ = ℂΔE₄E₆`, `S₂₆ = ℂΔE₄²E₆` for `D < 0`): **`kohnenZagier{Delta, DeltaE4, DeltaE4Sq, Ten, Twelve, Fourteen}SquareClassAllD`** and exact vanishing equivalences **`{hSix, hEight, hTenPos, hTen, hTwelve, hFourteen}_coeff_squareClass_eq_zero_iff`**.
  - No named inputs.
- **Statement.** Unites S82–S85's quaternionic Brandt matrices, Rankin–Selberg central `L`-products, and half-integral Kohnen plus-space coefficients into the `CauchyDirichlet` Bell/Witt/Hopf algebra, closing `Brandt.lean`'s two open items, closing `S57(g)`, and extending Kohnen–Zagier to all non-fundamental discriminants `|D| m²` (`m ≥ 1`).
- **Classical link.** M. Eichler (1955); B. H. Gross (1987), §1–4; W. Kohnen & D. Zagier, *Invent. Math.* 64 (1981), Corollary 1; G. Shimura, *Ann. of Math.* 97 (1973).
- **Open.** Multi-dimensional level-one cusp spaces (`S₂₄`, `S₂₈`, …); genus-2 quaternionic theta series / Yoshida lifts (`37a1` in `ker Φ`, S87).

### 1.246 Canonical `Mp₂(ℤ) → Γ₀(4)` metaplectic-to-Shimura factorization (odd & even rank), `(O(V), Mp₂(ℤ))` Howe dual-pair intertwining, and metaplectic lattice formulas for Tunnell & Gross

- **Status.** Proved in Lean (12 Dec 2026, S86; standard axioms only — `propext`, `Classical.choice`, `Quot.sound`; zero `sorry`, zero warnings; 2 files, 2,275 lines):
  - `TauTrack/Braiding/MetaplecticHoweBridge.lean` (1,882 lines):
    - Proves `(thetaAutomorphy (toSL g) τ * mAut 1 g τ) ^ 8 = 1` on connected `ℍ` for every `g ∈ toSL⁻¹(Γ₀(4))`, constructing the group homomorphism `shimuraPhase : (Gamma0 4).comap toSL →* ℂˣ` with `shimuraPhase ⟨s⁴, _⟩ = -1`, canceling `weilRep (s⁴) = (-1)^m`, and factoring `rhoShimura hEven : Gamma0 4 →* (End ℂ (ℂ[L*/L]))ˣ` through **all** of `Γ₀(4)` for EVERY even Euclidean lattice `L` of ANY rank `m` (odd or even), with **`thetaVec_smul_gamma0`** (`thetaVec hEven (γ • τ) = thetaAutomorphy γ τ ^ m • rhoShimura hEven ⟨γ, hγ⟩ (thetaVec hEven τ)`), `rhoShimura (-1) = chargeConj`, `rhoShimura T = weilT`, and `rhoShimura (U_{4N}) = 1` whenever `2N` kills `L*/L`.
    - Formalizes genus-1 `(O(V), Mp₂(ℤ))` Howe dual-pair intertwining (**`howeDualPair_genus1`**, **`howeLatticeIsometry_intertwines_{weilRep, rhoShimura}`**, **`howeEuclideanBridge`**).
    - Builds a general Cholesky rank-`3` even-lattice engine `evenTernaryLattice S` (`gaussSign = 3 : ZMod 8`, `weilRep (s⁴) = -1`, **`not_exists_weilRep_evenTernaryLattice_comp_toSL`**) and instantiates all six Tunnell (`N = 32`: `tunnellLattice8`, `tunnellLattice32`) and Gross (`N = 11`: `grossLattice11_{1,2}`; `N = 37`: `grossLattice37_{A,C}`) ternary lattices, proving **`tunnell_metaplectic_difference_law`**, **`grossThetaDiff11_coeff_eq_grossM11`**, and **`grossThetaDiff37_coeff_eq_grossM`**.
  - `TauTrack/GrossZagier/FrameworkUnification.lean` (393 lines):
    - Capstone synthesis uniting `QuaternionBrandtSystem`, `SquareClassAllD`, `MetaplecticHoweBridge`, `TunnellWaldspurger`, and `GrossDefiniteFormula`: proves **`tunnell_waldspurger_metaplectic_lattice`** & **`L_twist_eta32_one_eq_zero_iff_metaplecticRep`** (`L(f₃₂ ⊗ χ_{-n}, 1) = 0 ↔ rep(L₈, 2n) = 2 · rep(L₃₂, 2n)`), **`gross_definite_formula_{11, 37b}_metaplectic_lattice`** & **`L_twist_{eta11, cusp37b}_one_eq_zero_iff_metaplecticRep`**, **`gross37a1_metaplectic_obstruction`**, **`brandtBell_witt_unification_{11, 32, 37b}`**, and **`kohnenZagier_allSix_squareClass_package`**.
  - No named inputs.
- **Statement.** Upgrades `Braiding/HalfIntegralBridge` from even-rank generator laws to a canonical `Γ₀(4)` homomorphism for arbitrary-rank (including odd-rank half-integral-weight) even lattices, establishes `(O(V), Mp₂(ℤ))` Howe intertwining, and expresses S85's Tunnell–Waldspurger and Gross central `L`-value formulas directly via central-charge-`3` metaplectic Euclidean lattices.
- **Classical link.** A. Weil, *Acta Math.* 111 (1964); G. Shimura, *Ann. of Math.* 97 (1973); R. Howe, *Proc. Symp. Pure Math.* 33 (1979); R. E. Borcherds, *Invent. Math.* 132 (1998).
- **Open.** All-genera Noether moment map and Casimir conservation on `Sp(2g, ℝ)/U(g)` (S88).

### 1.247 All-genera vector-valued metaplectic Siegel `Φ`-tower on `ℂ[(L^∨ / L)^g]`, Cauchy direct-sum orthogonality, Poisson inversion (odd & even rank), and `(O(V), Sp(2n, ℤ))` Howe intertwining

- **Status.** Proved in Lean (12 Dec 2026, S87; standard axioms only — `propext`, `Classical.choice`, `Quot.sound`; zero `sorry`, zero warnings; 1 file, 1,955 lines):
  - `TauTrack/Braiding/SiegelMetaplecticTower.lean` (1,955 lines):
    - **Closes the even-rank caveat in `Siegel/ThetaInversionLattice.lean` (line 231)**: proves `gaussSum_eq_covolume_inv_mul_allRank` and **`covolume_piLattice_allRank`** (`covolume(Lⁿ) = covolume(L)ⁿ` for EVERY Euclidean `ZLattice` `L` of ANY rank, odd or even).
    - Constructs the degree-`n` shifted & vector-valued Siegel theta series **`siegelThetaVec`** (`ℍ_n → ((n → latticeModule hEven) → ℂ)`) for **every** even Euclidean lattice `L` of **any** rank (odd or even) and any discriminant, proving holomorphy `differentiableOn_siegelThetaVec`, zero-coset recovery `siegelThetaVec_zero`, and genus-1 recovery `siegelThetaVec_m1` (`= thetaVec hEven τ`).
    - Proves block-diagonal factorization `siegelThetaVec_fromBlocks`, exact Siegel boundary behavior **`tendsto_siegelThetaVec_pinch`** (lowering to `Θ_L^{(n)}(Z) a` when the boundary coset `b = 0`, and **vanishing automatically `→ 0` for every non-zero boundary coset `b ≠ 0`**), the `ℕ`-indexed tower `siegelThetaTower`, and universal all-rank/all-level genus-of-birth theorems (`siegelTheta_tower_eq_of_le`, `tendsto_siegelThetaDiff_pinch_zero_iff`).
    - Proves **all-genera Cauchy direct-sum orthogonality**: quadratic-module isometry `orthSumLatticeIsometry` and **`siegelThetaVec_orthSum`** (`Θ_{L₁ ⊕ L₂}^{(n)}(Z)(a₁ ⊕ a₂) = Θ_{L₁}^{(n)}(Z)(a₁) · Θ_{L₂}^{(n)}(Z)(a₂)`).
    - Proves **all-genera symplectic metaplectic generator laws**: `siegelThetaVec_gT` (`weilTSiegel`), `siegelThetaVec_gU` (`weilUSiegel`), **`siegelThetaVec_inversion_imag_allRank`** (`weilFSiegel` on the imaginary cone `{iY : Y > 0}` in **every** rank, odd or even!), and **`siegelThetaVec_inversion_evenRank`** / **`siegelThetaVec_gJ`** (full holomorphic `ℍ_n` Poisson inversion for even rank `2k`), plus all-genera `(O(V), Sp(2n, ℤ))` Howe intertwining (`howeDualPair_allGenera`, `howeLatticeAllGeneraBridge`).
  - No named inputs.
- **Statement.** Extends `SiegelPhiTower` from scalar even-unimodular lattices of rank `8m` to vector-valued Siegel theta series on `ℂ[(L^∨ / L)^g]` for arbitrary even Euclidean lattices of any discriminant and any rank (odd or even) across all genera `g`.
- **Classical link.** C. L. Siegel, *Ann. of Math.* 36 (1935); A. Weil, *Acta Math.* 111 (1964); R. Howe, *Proc. Symp. Pure Math.* 33 (1979); R. E. Borcherds, *Invent. Math.* 132 (1998).
- **Open.** Symplectic double-cover presentation `Mp(2n, ℤ)` for `n ≥ 2`; all-genera symplectic Noether Casimirs (S88).

### 1.248 Genus-2 quaternionic Yoshida lifts (`N = 11, 32, 37`), exact genus of birth `= 2` in `ker Φ`, unconditional Böcherer central `L`-value bridge, and `37a1` multi-class twisted Böcherer non-vanishing

- **Status.** Proved in Lean (12 Dec 2026, S87; standard axioms only — `propext`, `Classical.choice`, `Quot.sound`; zero `sorry`, zero warnings; 3 files, 3,705 lines):
  - `TauTrack/GrossZagier/YoshidaGenusTwo.lean` (1,938 lines):
    - Builds the rational-Cholesky rank-`4` even Euclidean lattice engine `evenQuaternaryLattice G` (`gaussSign = 4 : ZMod 8`, `weilRep (s⁴) = 1`, `repNumber_evenQuaternaryLattice`, `hasSum_siegelTheta_evenQuaternaryLattice`, `siegelTheta_fricke_evenQuaternaryLattice`) and instantiates all ten quaternary lattices across levels `11`, `32`, and `37`.
    - Constructs the all-genera Saito–Kurokawa–Yoshida cusp lifts **`yoshidaCusp11`** (`(3Θ_{O₁} − 2Θ_{O₂} − Θ_{I₁₂})/12`), **`yoshidaCusp32`** (`(Θ_{R₁} − 3Θ_{R₂} + 2Θ_{I₁₂})/6`), and **`yoshidaCusp37b`** (`(Θ_A + Θ_B − Θ_C − Θ_D)/2`), proving each vanishes identically at genera `0` and `1`, satisfies **`tendsto_yoshidaCusp{11,32,37b}_pinch_zero`** (`∈ ker Φ` at genus `2`), and is non-zero on `ℍ_2` (**`exists_yoshidaCusp{11,32,37b}_genus2_ne_zero`**, **exact genus of birth = 2**).
    - Proves the complete `3 × 3` level-`37` Yoshida eigenbasis table (`yoshidaLift37_spectral_decomp`), `O(3)`-isometry of the trace-zero ternary lattices `R₂⁰ ≃ R₃⁰` giving **`ternaryTheta37a_vanishes_allGenera`**, and non-vanishing of the diagonal `(37a1, 37a1)` lift **`yoshidaDiag37a`** (`(Θ_C − Θ_D)/2`, projecting under `Φ` to `cusp37a` at genus `1`).
  - `TauTrack/GrossZagier/BochererBridge.lean` (1,472 lines):
    - Proves `GL(2, ℤ)`/`SL(2, ℤ)` invariance of genus-2 Gram counts `quatRep2`, free `SL(2, ℤ)`-action on `det T > 0` pairs (`sl2_free_on_posDet`, `card_autSL2_dvd_quatRep2`), and the uniform unit-embedding bijection **`quatRep2OrderEquiv`** (`quatRep2Set G_O (principalMatCan D) ≃ Oˣ × embSet b D`), yielding **`quatRep2_order_principalMat`** (`r_O^{(2)}(T_red(D)) = |Oˣ| · #Emb(O_D, O)`) across all orders and `r_I^{(2)}(T_red(D)) = 0` across all connecting ideals (`gram12`, `gramI12`, `gramB`, `gramD`).
    - Proves `yoshidaCoeff11 (principalMatRed D) = grossM11 D`, `yoshidaCoeff32 (principalMatRed (-n)) = (tunnellSeries 1).coeff n` (`n ≡ 3 mod 8`), `yoshidaCoeff37b (principalMatRed D) = grossM D`, and `yoshidaCoeff37a (principalMatRed D) = embC D`, closing **`bocherer_central_L_{11, 32, 37b}`** (`√|D| L(f_N, 1) L(f_N ⊗ χ_D, 1) = c_N π² ⟨f_N, f_N⟩ · a(T_red(D); Y_N)²`) across all inert negative fundamental discriminants, plus exact multi-class twisted Böcherer sums for `37a1` at `D = -15` (**`bochererSum37a_neg15_trivial`** `= 0`, **`bochererSum37a_neg15_genus`** `= 2 ≠ 0`) and `D = -23` (**`bochererSum37a_neg23_trivial`** `= 0`, **`bochererSum37a_neg23_cubic`** `= 3/2 ≠ 0`).
  - `TauTrack/GrossZagier/AllGeneraUnification.lean` (295 lines):
    - Capstone synthesis uniting `SiegelMetaplecticTower`, `YoshidaGenusTwo`, and `BochererBridge`: proves `evenTernaryLattice_allGenera_tower`, `evenQuaternaryLattice_allGenera_tower`, exact analytic ↔ arithmetic Fourier identifications `yoshidaCusp{11,32,37b}Coeff_eq_yoshidaCoeff{11,32,37b}` and `yoshidaDiag37aCoeff_eq_yoshidaCoeff37a`, and master theorems **`yoshida_bocherer_master_{11, 32, 37b, 37a}`**.
  - No named inputs.
- **Statement.** Constructs the genus-2 quaternionic Yoshida cusp lifts at levels `11`, `32`, and `37` inside the all-genera Siegel `Φ`-tower, proves their exact genus of birth is `2`, links their discriminant-`D` Siegel Fourier coefficients unconditionally to central `L`-values (Böcherer's formula), and resolves `37a1`'s all-genera ternary invisibility via twisted class-character Böcherer sums on `yoshidaDiag37a`.
- **Classical link.** H. Yoshida, *Siegel's modular forms and the arithmetic of quadratic forms*, Invent. Math. 60 (1980), 193–248 (§6 Example 2); S. Böcherer, *Math. Z.* 189 (1985), 81–110; M. Furusawa & K. Morimoto (2021).
- **Open.** Full class-group orbital Böcherer identity across arbitrary ideal classes `[T] ∈ Cl(D)` for general `D < 0`; paramodular level `K(N)` eigenform theory (`N = 277`).

### 1.249 All-genera symplectic Noether moment map, Siegel–Kähler geodesic equation (`Z̈ = −i Ż Y⁻¹ Ż`), Humbert orbifold walls, and vector-valued theta / Yoshida factorization along decoupled trajectories

- **Status.** Proved in Lean (12 Dec 2026, S88; standard axioms only — `propext`, `Classical.choice`, `Quot.sound`; zero `sorry`, zero warnings; 4 files, 3,444 lines):
  - `TauTrack/S73/NoetherAllGenera.lean` (651 lines):
    - Proves universal vanishing of every odd Casimir **`trace_charge_odd_pow_eq_zero`** (`tr(μ^{2k+1}) = 0` via `J μ J⁻¹ = -μ`), full `Sp(2n, ℝ)` geodesic equivariance **`isCSGeodesic_act`** & adjoint moment-map transformation **`charge_act_eq`** (`μ ↦ (εMε) μ (εMε)⁻¹`), and `Sp(2n, ℤ)`-orbifold invariance of all Casimirs **`casimir_act_invariant`**.
    - Defines the elliptic cone-point rotational Noether charge `coneAngularMomentum Z₀ μ := tr(J_{Z₀} μ)` (recovering `NoetherOrbifold`'s `J_i = N + X` at `i` and `(2/√3) J_ρ` at `ρ` in genus `1`), proves stabilizer invariance **`coneAngularMomentum_invariant_of_fix`** for every `M ∈ Stab_{Sp(2n, ℝ)}(Z₀)`, and proves the all-genera modular inversion bounce **`act_J_geodesic_through_I`** (`act J (Z t) = Z (-t)` for every geodesic through `i · 1_n`).
    - Constructs the all-genera Cartan flat `xiFlatN a`, `yFlatN a t` (`flatN_eq`), computing all even Casimirs **`trace_charge_flatN_even`** (`tr(μ^{2k}) = 2 ∑_{i ∈ n} a_i^{2k}`), stationary equivalence `tr(μ²) = 0 ↔ a = 0`, and the characteristic polynomial **`charpoly_charge_flatN_sq`** (`det(X · I_{2n} − μ²) = (∏_{i ∈ n} (X − a_i²))²`).
  - `TauTrack/S73/NoetherSiegelCalculus.lean` (1,130 lines):
    - **Closes the open remark on line 41 of `TauTrack/S73/NoetherGenusTwo.lean`**: proves exact equivalence **`isCSGeodesic_complexStructure_iff_isSiegelGeodesic`** between `IsCSGeodesic` (`J̈ = J J̇²`) and Siegel's matrix geodesic equation **`isSiegelGeodesic_complex_accel`** (`Z̈ = −i Ż Y⁻¹ Ż`, recovering `NoetherOrbifold.IsGeodesic` at `n = Fin 1` via `isSiegelGeodesic_fin1_iff`).
    - Extracts the explicit `(N_μ, A_μ, X_μ)` block decomposition of `J · μ` (`chargeSiegel_eq_hamiltonianField`), proves the **all-genera matrix Gauss quadratic locus** **`chargeSiegel_quadratic_eq_zero`** (`X N_μ X + Y N_μ Y − A_μ X − X A_μᵀ + X_μ = 0`), proves the **Kähler–Casimir energy theorem** **`trace_chargeSiegel_sq_eq_metricForm`** / **`cx_trace_chargeSiegel_sq_eq_hermForm`** (`tr(μ²) = 2 · Siegel.metricForm Y Ż Ż = 2 · Siegel.hermForm Y Ż Ż ≥ 0`, `= 0 ↔ Ż = 0`), and proves the all-genera cusp-height bound **`siegel_height_bound`** (`2 tr((N_{μ,0} Y(t))²) ≤ tr(μ₀²)`).
  - `TauTrack/S73/NoetherBlockSplitting.lean` (1,349 lines):
    - Establishes universal symplectic involution orbifold walls (`M ∈ Sp(2n, ℝ)` with `M² = 1`), parallel/transverse `sp(2n, ℝ)` projections, Pythagorean Casimir decomposition **`trace_sq_eq_parallel_add_transverse`** (`tr(μ²) = tr(μ_∥²) + tr(μ_⊥²)`), and **`stays_on_orbifoldWall_iff`**.
    - Instantiates all-genera reducible Humbert product walls `ℍ_a × ℍ_b ↪ ℍ_{a ⊕ b}` (`PBlock a b`, **`stays_on_blockDiagonal_iff`**, `sympDirectSum` decoupled geodesics with Casimir additivity, and 2-plane coupled escape witnesses **`transverseChargeOf_rotatedBlock_ne_zero`** for any `i₀ : a`, `j₀ : b` with `r₁ ≠ r₂`), symmetric swap Humbert walls `H₄` (`PSwap a`, **`stays_on_swapHumbertWall_iff`**), and equi-diagonal intersection `H₁ ∩ H₄` (**`stays_on_equiDiagonal_iff`**).
    - Bridges Noether transverse charges to S87's `SiegelMetaplecticTower`: **`siegelThetaVec_factors_along_geodesic`** (all-time coset-tuple factorization across every even Euclidean lattice of odd or even rank), **`stays_on_towerStep_iff`**, and **`siegelThetaTower_factors_along_geodesic`**.
  - `TauTrack/S73/NoetherUnification.lean` (314 lines):
    - Synthesizes `noether_symplectic_orbifold_master`, `noether_siegel_kaehler_master`, `noether_cartan_flat_spectrum`, `noether_humbert_walls_master`, and proves **`yoshidaCusp11_along_humbertGeodesic`**, **`yoshidaCusp32_along_humbertGeodesic`**, and **`yoshidaDiag37a_along_equiDiagonalGeodesic`**.
  - No named inputs.
- **Statement.** Lifts the symplectic Noether moment map, Casimir spectrum, Kähler geodesic equations, cone-point invariants, and Humbert orbifold wall criteria from `g = 1, 2` to arbitrary genus `n`, welding them directly to `Siegel/Kaehler.lean` and S87's all-genera Siegel–Metaplectic–Yoshida `Φ`-tower.
- **Classical link.** C. L. Siegel, *Symplectic Geometry*, Amer. J. Math. 65 (1943), 1–86; G. Humbert, *J. Math. Pures Appl.* (5) 5 (1899), 233–350; H. Maass, *Siegel's Modular Forms and Dirichlet Series*, LNM 216 (1971).
- **Open.** Closed geodesic lengths and matrix-class orbital integrals on `Sp(2n, ℤ)\ℍ_n` (`n ≥ 2`).

### 1.250 Universal all-`D` Klein-quadric orbital Böcherer dichotomy for `37a1` (`yoshidaDiag37a`), Heegner class-number-one embedding vanishing `embC D = 0`, and Tunnell's (1983) congruent-number equivalence (`n ≡ 3 mod 8`) with Fermat's rank-0 descent on `E32Q`

- **Status.** Proved in Lean (12 Dec 2026, S89; standard axioms only — `propext`, `Classical.choice`, `Quot.sound`; zero `sorry`, zero warnings; 2 files, 3,303 lines):
  - `TauTrack/GrossZagier/OrbitalBocherer37.lean` (1,652 lines):
    - Formalizes Gauss reduction existence **`exists_sl2_mem_reducedEvenForms`**, uniqueness **`eq_of_mem_reducedEvenForms_of_sl2_conj`**, and proper automorphism cardinalities `autSL2Card_of_mem_reducedEvenForms` (`∈ {2, 4, 6}`) on `reducedEvenForms D` for every `D < 0`, proving the free `SL(2, ℤ)` orbit-sum identity **`orbitalRepSum_eq_card_sl2Orbits`**.
    - Constructs the integer Plücker map `pluckerInt`, Pfaffian quadric `pfInt`, `6 × 6` exterior-square Gram matrix `wedge2Gram` (`det_gramMat2_eq_wedge2Gram`), Euclidean `SL(4, ℤ)` skew-symmetric normal form **`exists_sl4_actPlucker4_eq_gcd6`** (`p ↦ ![gcd6 p, 0, 0, 0, 0, 0]`, giving `pluckerFiberQuotEquiv_of_gcd6_eq`), and the **Klein signed-permutation `Λ²` isometry** **`kleinIso37`** (`p ↦ ![p 0, p 2, -p 4, p 1, -p 3, p 5]`) between `wedge2Gram gramC.G` (`R₂`) and `wedge2Gram gramD.G` (`I₂₃`) preserving both `pfInt` and `gcd6` (`pfInt_kleinIso37`, `gcd6_kleinIso37`, `wedge2Gram_kleinIso37`).
    - Proves **universal all-`D` untwisted orbital Böcherer vanishing** **`orbitalBochererSum37a_eq_zero`** / **`orbitalBochererSum_yoshidaDiag37a_eq_zero`** (`∑_{T ∈ reducedEvenForms D} yoshidaCoeff37a T / autSL2Card T = 0` for **every** integer `D < 0`), **class-number-one embedding exclusion** **`embC_eq_zero_of_card_reducedEvenForms_eq_one`** & **`embC_heegner_eq_zero`** (`embC D = 0` across all 9 Heegner discriminants `{-3, -4, -7, -8, -11, -19, -43, -67, -163}`), **unconditional `L(cusp37b ⊗ χ_D, 1) ≠ 0`** across all 4 inert Heegner discriminants (`D = -8, -19, -43, -163`: **`L_twist_cusp37b_one_ne_zero_{neg8, neg19, neg43, neg163}`**, extending beyond the `|D| ≤ 120` table via `embA_neg163`), and **`orbitalBocherer37a_dichotomy`** pairing all-`D` untwisted vanishing with non-vanishing twisted `Cl(-15)` (`= 2`) and `Cl(-23)` (`= 3/2`) character sums.
  - `TauTrack/GrossZagier/TunnellCongruentNumber.lean` (1,651 lines):
    - Formalizes `IsCongruentNumber n` (matching `google-deepmind/formal-conjectures` #316) and `congruentCurve n` (`y² = x³ − n² x`, `congruentCurve 1 = E32Q`), proving the rational right-triangle ↔ non-`2`-torsion point equivalence `isCongruentNumber_iff_exists_point_y_ne_zero` and — via `ShortNagellLutz.isInteger_of_torsion` and squarefree scaling — that **every rational torsion point of `congruentCurve n` (`n ≥ 1`) is `2`-torsion** (**`two_nsmul_eq_zero_of_isOfFinAddOrder_congruentCurve`**, `y = 0`), yielding **`isCongruentNumber_iff_finrank_ne_zero`**.
    - Proves **Fermat's infinite descent** **`not_exists_pow_four_sub_pow_four_eq_sq`** (`u⁴ − v⁴ ≠ w²` in `ℕ₊`), deducing **`not_isCongruentNumber_one`**, **`finrank_point_E32Q`** (`rank E32Q(ℚ) = 0`), entire continuation `exists_isContinuationOn_univ_E32Q`, and **Clause 1 (`analyticOrderAt_eq_finrank_E32Q`) of `E32Q.BirchSwinnertonDyer` unconditionally**.
    - Proves **all-`m` modularity** **`qExpansion_twistChiD_eta32_eq_congruentCurve_LFunction`** for every squarefree `n ≡ 3 (mod 8)` (at `p = 2`, `p ∣ n`, and `p ∤ 2n`), entire continuation `exists_isContinuationOn_univ_congruentCurve`, unconditional **`L_congruentCurve_one_eq_zero_iff`**, **Tunnell's (1983) full equivalence** **`tunnell_congruent_number_iff`** / **`tunnell_congruent_number_iff_ternary`** (`IsCongruentNumber n ↔ (tunnellSeries 1).coeff n = 0 ↔ yoshidaCoeff32 (principalMatRed (-n)) = 0 ↔ #{x² + 2y² + 8z² = n} = 2 · #{x² + 2y² + 32z² = n}` under `(congruentCurve n).BirchSwinnertonDyer` or its rank clause alone), and unconditional rank-`0` (`n = 3, 11, 19`: `L(E_n, 1) ≠ 0`) and rank-`2` (`n = 219 = 3 · 73`: `isCongruentNumber_219`, `L_congruentCurve_219_one_eq_zero`) witnesses.
  - No named inputs on the unconditional theorems; `(congruentCurve n).BirchSwinnertonDyer` (or its rank clause) is the classical conditional hypothesis of Tunnell's reverse implication (`c_n = 0 → IsCongruentNumber n`).
- **Statement.** Upgrades `BochererBridge`'s `D = -15, -23` witnesses to all `D < 0` via an explicit Klein-quadric `Λ²` signed-permutation isometry between `R₂` and `I₂₃`, and closes the elliptic-curve arithmetic (`congruentCurve n`, Fermat descent, Nagell–Lutz torsion, all-`m` `LFunction` match) turning S85/S87's level-`32` Tunnell–Waldspurger–Yoshida theorem into Tunnell's full 1983 congruent-number equivalence (`n ≡ 3 mod 8`) and the unconditional `E32Q` BSD rank clause.
- **Classical link.** J. B. Tunnell, *A classical Diophantine problem and modular forms of weight 3/2*, Invent. Math. 72 (1983), 323–334; P. de Fermat (~1659); H. Yoshida, *Invent. Math.* 60 (1980); S. Böcherer, *Math. Z.* 189 (1985).
- **Open.** Even congruent numbers `n ≡ 6 (mod 8)` (`η(8z)η(16z)θ(4z)` channel) and unconditional Coates–Wiles / Rubin CM descent discharging `c_n ≠ 0 → ¬ IsCongruentNumber n` without assuming BSD. (Update 15 Dec 2026: the even classes and `n ≡ 6 (mod 8)` are done in 1.285; the Coates–Wiles half is open.)

### 1.251 Level-11 official TauCeti BSD consolidation (9-prime `Ш(11a1/ℚ)[p] = 0`), native Siegel–Metaplectic–Böcherer BSD packages, and the formal Siegel–Metaplectic ↔ Tate BSD Equivalence Conjecture

- **Status.** Proved in Lean (12 Dec 2026, S89, refined in S90; standard axioms only — `propext`, `Classical.choice`, `Quot.sound`; zero `sorry`, zero warnings; 2 files, 1,166 lines):
  - `TauTrack/BSDLadder/Level11BSDConsolidation.lean` (300 lines):
    - Unites `Szpiro/{EichlerShimura11, ManinLattice11, SelmerBound11}` with `Heegner/Level11HeegnerSystem` directly on `(TauCeti.WorkedExamples.curve11a2.baseChange ℚ)`, exporting unconditional `modularity_curve11a2`, `exists_isContinuationOn_univ_curve11a2`, `L_curve11a2_one_eq_period_div_five` (`F(1) = Ω / 5`), **`analyticOrderAt_eq_finrank_curve11a2`** (BSD rank clause), `bsdQuotient_curve11a2` (`= Ω · #Ш / 5`), and **`birchSwinnertonDyer_curve11a2_iff`** (`BirchSwinnertonDyer ↔ (Finite Ш → #Ш = 1)`).
    - Proves generic `D = -8` non-divisibility `heegnerPointNeg8_not_mem_nsmul_of` and adds two new unconditional ring-class Heegner–Kolyvagin certificates over `ℚ(√−2)`: **`sha_11a1_twentythree_eq_bot`** (`p = 23`, `ℓ = 23`, `#E^{(−8)}(𝔽₂₃) = 23 · 1`) and **`sha_11a1_thirtyseven_eq_bot`** (`p = 37`, `ℓ = 61`, `#E^{(−8)}(𝔽₆₁) = 37 · 2`), assembling **`torsionBy_sha_curve11a2_eq_bot_of_mem`** (**`Ш(11a1/ℚ)[p] = 0` unconditionally across all 9 primes `{2, 3, 5, 7, 13, 17, 19, 23, 37}`**) and **`birchSwinnertonDyer_curve11a2_of_sha_away`**.
  - `TauTrack/GrossZagier/SiegelMetaplecticBSD.lean` (866 lines):
    - Defines the native Siegel–Metaplectic–Böcherer BSD structures **`RankZeroSiegelMetaplecticBSD`** and **`RankOneSiegelMetaplecticBSD`**, constructing unconditional instances **`siegelMetaplecticBSD_11a1`** (`c₁₁ = 2/5`), **`siegelMetaplecticBSD_32a2`** (`c₃₂ = 1/2`), **`siegelMetaplecticBSD_37b1`** (`c₃₇b = 4/3`), and **`siegelMetaplecticBSD_37a1`** (all-genera ternary cancellation + `yoshidaDiag37a` + universal all-`D` orbital Böcherer vanishing + `Cl(-15)` twist + `L'(cusp37a, 1) > 0`), plus **`siegelMetaplecticBSD_J0_37_split`** (also surfacing `eichler_count_37_allD`).
    - Defines `SiegelMetaplecticBSDDatum E`, `MatchesTateBSD`, **`SiegelMetaplecticBSDRealizationConjecture`**, and **`SiegelMetaplecticTateEquivalenceConjecture : Prop`**, proving **`matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha`** (`d.MatchesTateBSD ↔ (E.BirchSwinnertonDyer ∧ Finite E.sha)` for every `E/ℚ`), **`siegelMetaplecticTateEquivalence_implies_tauCetiBSD`**, and **`siegelMetaplecticTateEquivalence_iff_of_realization`**.
    - Constructs unconditional **`datum11a1`**, **`datum32a2`** (proving positivity of `ModularForm.L two_pos eta32FormGamma0 1` along the positive imaginary axis via `TauTrack.eta_I_mul_re`), and **`datum37a1`**, and proves the channel bridge theorems **`tateBridge_11a1`** (including `eichler_count_11_allD`), **`tateBridge_32a2_and_tunnell`** & **`tateBridge_congruentCurve_three`** (including `datum32a2.r_aut = rank E32Q`, `¬ IsCongruentNumber 3`, and `analyticOrderAt_eq_finrank_congruentCurve_three`), and **`tateBridge_37a1`**.
- **Statement.** Consolidates all unconditional `11a1` BSD ingredients (`2`-descent, `5`-isogeny Greenberg–Wiles duality, `D = -7, -8` Heegner–Kolyvagin across 9 primes), packages our native Siegel–Metaplectic–Böcherer BSD invariants across `11a1`, `32a2`, `37b1`, and `37a1`, and formalizes the equivalence conjecture and proved bridge theorems between our `Φ`-tower datum and Tate's `WeierstrassCurve.BirchSwinnertonDyer`.
- **Update (14 Dec 2026).** Superseded in scope by 1.256: `Ш(11a1/ℚ)[p] = 0` at every prime inert in `ℚ(√−7)` or `ℚ(√−2)` (`Index11/ShaInert.lean`), and the Heegner points are divisible by no `n ≥ 3` (`Index11/AllPrimes.lean`).
- **Classical link.** B. J. Birch & H. P. F. Swinnerton-Dyer, *J. Reine Angew. Math.* 218 (1965), 79–108; J. Tate, *Séminaire Bourbaki* 306 (1966); V. A. Kolyvagin (1988, 1990); B. H. Gross (1987); S. Böcherer (1985, 1986).
- **Open.** Effective Silverman `|ĥ − h| ≤ C` canonical-height bound in Mathlib/TauCeti (required to bound the Heegner index across infinitely many primes `p` simultaneously) and paramodular `GSp₄` `Φ`-tower channels in analytic rank `≥ 2`.

### 1.252 Deep Lean consolidation: shared Cholesky/`EvenQuatGram` engine, `SiegelPhiBridge`, general `KleinOrbitalBocherer`, `SiegelNoether/` promotion, 4-way Gross-height splits, `datum32a2`, and unconditional `congruentCurve 3` (`288a1`) BSD rank clause

- **Status.** Proved in Lean (13 Dec 2026, S90; standard axioms only — `propext`, `Classical.choice`, `Quot.sound`; zero `sorry`, zero warnings):
  - **Shared Siegel lattice & `Φ`-tower layer**:
    - `TauTrack/Siegel/LatticeCholesky.lean` (885 lines): `Braiding`-free ternary (`PosDefTernary`, `evenTernaryLattice`) and rational quaternary (`PosDefEvenQuaternary`, `evenQuaternaryLattice`) Cholesky engine shared across `MetaplecticHoweBridge`, `YoshidaGenusTwo`, and `EvenQuatGram`.
    - `TauTrack/Siegel/EvenQuatGram.lean` (442 lines): single unified `EvenQuatGram N` implementation (lattices, level, weight-2 theta series on `Γ₀(N)`, box shell counting) backing `GramPrime`, `Gram32`, `Gram37`, and `Gram389`.
    - `TauTrack/Siegel/SiegelPhiBridge.lean` (405 lines): functorial reindexing (`fin2EquivSum`, `towerEquivFin`, `SiegelModularForm.reindex`) proving exact agreement `siegelPhi_eq_phi` between the degree-2 Fourier–Jacobi `siegelPhi` and the all-genera `phi` / `tower` stack.
  - **Klein quadric & general `Λ²`-isometry orbital cancellation**:
    - `TauTrack/Siegel/KleinQuadric.lean` (223 lines) & `TauTrack/S52/KleinBridge.lean` (127 lines): pure-Mathlib `Λ²(R⁴) ≃ R⁶` Plücker/Pfaffian/Cauchy–Binet package linked to `S43.pluckerZ`.
    - `TauTrack/GrossZagier/KleinOrbitalBocherer.lean` (1,219 lines): general **`orbitalRepSum_eq_of_kleinIso`** & **`orbitalRepSum_evenQuatGram_eq_of_kleinIso`** proving all-`D < 0` orbital Böcherer equality for any two even quaternary Gram matrices intertwined by a `(pfInt, gcd6, Λ²)`-isometry, streamlining `GrossZagier/OrbitalBocherer37.lean` to 532 lines.
  - **Symplectic Noether promotion & level-37b Humbert factorization**:
    - Moved `TauTrack/S73/Noether*.lean` to dedicated `TauTrack/SiegelNoether/` (`Noether{Orbifold, GenusTwo, AllGenera, SiegelCalculus, BlockSplitting, Unification}`) and proved **`yoshidaCusp37b_along_humbertGeodesic`** in `SiegelNoether/NoetherUnification.lean` (364 lines).
  - **Elementary three squares & modular 4-way Gross-height splits**:
    - `TauTrack/S73/ThreeSquaresMod8.lean` (746 lines): elementary Dirichlet + Gauss–Seeber proof of `r3_ne_zero_of_mod_eight_three`.
    - Shared quaternionic/quadratic infrastructure `GrossZagier/{HasseMinkowskiQuat, QuadFieldConj, GrossGenusTheory}` (396 / 1,269 / 1,834 lines), consolidated `Orders11`/`Orders37`, and 4-way pipelines `GrossHeightTunnell{Orders, ClK, Fiber}` + `GrossHeightTunnell`, `GrossHeight11{Orders, ClK, Fiber}` + `GrossHeightPrime`, and `GrossHeight37{Orders, ClK, Fiber}` + `GrossHeight37`, exporting general-`D` Eichler counts **`eichler_count_11_allD`** and **`eichler_count_37_allD`** (and removing superseded `GrossZagier/Sheet.lean`).
  - **Congruent-number `n = 3` (`288a1`) & `SiegelMetaplecticBSD` completion**:
    - `TauTrack/GrossZagier/TunnellCongruentNumber.lean` (1,686 lines): wired `Zeta12/Rank288` (`congruentCurve_three_eq_curve288`) to prove unconditionally **`finrank_point_congruentCurve_three`**, **`not_isCongruentNumber_three`**, and **`analyticOrderAt_eq_finrank_congruentCurve_three`** (BSD rank clause for `E₃ : y² = x³ − 9x`).
    - `TauTrack/GrossZagier/SiegelMetaplecticBSD.lean` (866 lines): standardized the S89 capstone namespace and declarations, added unconditional **`datum32a2`**, and wired `¬ IsCongruentNumber 3` / `E₃` BSD rank clause and `eichler_count_{11,37}_allD` into the flagship bridge theorems.
  - No named inputs.
- **Statement.** Deduplicates the quaternary Gram/Cholesky/Klein/Gross-height proof infrastructure across `Siegel/`, `SiegelNoether/`, `S52/`, `S73/`, and `GrossZagier/`, generalizes the Klein-quadric orbital Böcherer cancellation theorem beyond level 37, and completes the unconditional `32a2` datum and `n = 3` (`288a1`) congruent-number BSD rank bridge.
- **Classical link.** G. L. Dirichlet (1850) & C. F. Gauss (1831, Seeber review) for three squares; M. Eichler (1955) for optimal embedding counts; P. de Fermat / complete 2-descent for `n = 3` non-congruence.
- **Open.** Extending `KleinOrbitalBocherer` beyond `37a1` to higher odd-sign rank-`1` prime levels (`N = 43, 53, 61, …`).
- **Update (14 Dec 2026).** Done at `N = 43, 53, 61` as dual families (`GrossZagier/PrimeLevelDuality/`, 1.253), and at 43 in the form of level 37 (`OrbitalBocherer43.lean`, 1.257).

### 1.253 Duality along the ideal classes of a maximal order of prime level (`DualFamily`), and the vanishing of class-weighted sums for every newform of sign `−1`

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only):
  - `TauTrack/GrossZagier/KleinDuality.lean`: workshop copy of the file merged in `morley-smith-formal` (`orbitalRepSum_eq_dual`: `S_G(D) = S_{N·G⁻¹}(D)` for every `EvenQuatGram N` and `D < 0`).
  - `TauTrack/GrossZagier/PrimeLevelDuality/Basic.lean`: `orbitalSum`, `DualFamily N ι` (Gram matrices `c i j`, a permutation `w`, changes of basis with `c i (w j) = hᵀ · (N · (c i j)⁻¹) · h`), **`DualFamily.orbitalSum_eq`**, **`DualFamily.sum_eq_zero`** (every row sum against a vector `e` with `e ∘ w = −e` and weights invariant under `w` vanishes), **`DualFamily.sum_sum_eq_zero`**.
  - `TauTrack/GrossZagier/PrimeLevelDuality/Level{37,43,53,61}.lean`: the families `fam37`, `fam43`, `fam53`, `fam61` of all lattices `I_i⁻¹ I_j` (9, 16, 25, 25 Gram matrices), generated by `scripts/numerics/prime_level_duality_lean.py` from `scripts/numerics/quaternion_dual.py`; every identity is re-checked by Lean.
  - No named inputs.
- **Statement.** For a maximal order of the quaternion algebra ramified at `p` and `∞` with left ideal classes `I_1, …, I_h`, the rescaled dual of the lattice `I_i⁻¹ I_j` is `I_i⁻¹ I_j 𝔓` (`𝔓` the two-sided prime over `p`), so the dual permutes the second index by the Brandt matrix `B(p)`. With Klein duality this gives `S_{G_ij}(D) = S_{G_{i,w(j)}}(D)` for all `D < 0`, and the vanishing of `∑ a_i e_j/(w_i w_j) · S_{G_ij}(D)` for every `a` whenever `e ∘ w = −e`. The general statement about the dual is proved on paper (`docs/papers/tunnell-bocherer-siegel-tower/paper.tex`, Proposition "duality along the classes"); Lean has it at `p = 37, 43, 53, 61`, the script at `p = 11, 17, 19` as well.
- **Classical link.** `B(p)` is a permutation matrix acting on the eigenvector of a newform `f` of level `p` by `a_p(f)`, the sign of the functional equation (Eichler; Pizer 1980; Gross 1987, §§1–2). The vanishing for lifts with `L(f, 1) = 0` also follows from Böcherer–Schulze-Pillot (1992). The link made here: the vanishing is a consequence of Jacobi's theorem on complementary minors (the Hodge star on `Λ² ℤ⁴`), with no `L`-function. At `p = 37, 43, 53, 61` the anti-invariant vector is an eigenvector of `B(2)` with eigenvalue `a_2` of `37a1`, `43a1`, `53a1`, `61a1`.
- **Could parallel.** Eichler orders of squarefree level (one involution for each prime); non-hereditary orders (level 32, where every lattice is its own rescaled dual).
- **Open.** The statement about the dual for every `p` in Lean (needs ideals of maximal orders); the Brandt matrices of these families in Lean (so that "`e` is the eigenvector of `43a1`" is a theorem, not a script check); a quantity on the pair of exchanged lattices that sees `L′(f, 1)`.
- **Update (14 Dec 2026).** At level 43 the anti-invariant vector is a newform in Lean (`newform43`, 1.257); at 53 and 61 it is still a script check.

### 1.254 `L(E, 1) = Ω/8` for `E : y² = x³ − x` (`32a2`), by the lemniscate substitution

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only), `TauTrack/CentralValue32/`:
  - `JacobiQuartic.lean`: **`jacobi_quartic`** `φ(w)⁴ = φ(−w)⁴ + 16w·ψ(w²)⁴` in `ℤ⟦w⟧` and the derivative of `X = φ(−w)/φ(w)` (`lemniscate_deriv_series`), by the uniqueness of solutions of `θD = Z·D`.
  - `Mellin.lean`: **`mellinSide`** `L(f, 1) = ½ ∫₀¹ w^{−1/2}·P(w²)²P(w⁴)² dw` for `f = η(4z)²η(8z)²`.
  - `Lemniscate.lean`: **`lemniscateSide`**: the substitution `X = φ(−w)/φ(w)` carries that integral to `∫₀¹ dX/√(1 − X⁴)`.
  - `CentralValue.lean`: **`centralValue32`** `L(f, 1) = ϖ/4`; **`realPeriod32`** `Ω = 2ϖ` (with `isGlobalMinimal_E32Q`); **`centralValue32_period`** `L(f, 1) = Ω/8`; **`L_E32Q_one`**: every continuation of the `L`-series of `E32Q` to a neighbourhood of `1` has the value `Ω/8` there; `datum32a2_Q_aut_period`.
  - No named inputs.
- **Statement.** The exact central value of the congruent-number curve, in terms of the lemniscate constant and of the real period of the minimal model. `Ω/8 = Ω·c₂·#Ш/#E(ℚ)²_tors` with `c₂ = 2`, `#E(ℚ)_tors = 4`, `#Ш = 1`; the Tamagawa number and `Ш` are not computed in Lean.
- **Classical link.** Birch–Swinnerton-Dyer (1965) computed this value; the route here is the one of `S56/CentralValue27Final.lean` at conductor 27 (Mellin transform, a theta substitution, a beta integral), with Jacobi's quartic identity in the place of the cubic theta identity: the modular parametrisation of the Fermat quartic `X⁴ + Y⁴ = 1` by `X = φ(−w)/φ(w)`.
- **Could parallel.** `L(E_n, 1)` for the twists (Tunnell's `c_n²`): `Theorem level32(d)` of the paper becomes an exact value `L(E_n, 1) = c_n²·Ω/(8·…√n)` once the ratio theorem is combined with this.
- **Open.** `c₂ = 2` and `#E(ℚ)_tors = 4` as Lean statements about `E32Q`, giving the full BSD formula for `32a2` up to `Ш`.

### 1.255 Kronecker certificates (`KroneckerCert`), `Coeffs389` by the kernel, and modularity and the rank clause of BSD for 389a1 without hypotheses

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only; the kernel computations are `decide +kernel`, each about 30 s and 11 GB for the theta tables, a few seconds for the identity):
  - `TauTrack/BSDLadder/KroneckerCert.lean`:
    - **Shells from a packed histogram.** `boxPow B N f b₀ b₁ b₂ b₃` is the sum of `B^{f(x)/2}` over a box; **`boxPow_eq_sum`**: it is `∑_{m ≤ N} shellCount(2m)·Bᵐ`; **`shellCount_eq_of_boxPow`**: when `B` exceeds the number of points of the box the shells are the base-`B` digits, so one kernel computation gives all `r(2m)`, `m ≤ N`; **`agree_of_boxPow`** for the theta series of a lattice of level 389.
    - **Identities from one evaluation.** `ev B N A = ∑_{n ≤ N} aₙBⁿ`, `nu N A = ∑_{n ≤ N} |aₙ|`; **`ev_mul_modEq`** (multiplicative modulo `B^{N+1}`), **`nu_mul_le`** (submultiplicative), **`coeff_eq_zero_of_ev`**; `Cert B N A e m` closed under `+`, `−`, `·`, integer multiples (`Cert.add`, `Cert.sub`, `Cert.mul`, `Cert.C_mul`), **`Cert.coeff_eq_zero`**; `cert_of_agree`, `cert_theta_of_agree` for a series given by a table and for `q d/dq` of it.
  - `TauTrack/BSDLadder/Coeffs389/Theta{0,1,2,4,5,6,8,9,11,13,14,15,17,20}.lean`: the theta series of the 14 lattices in the support of the eigenvector, to `q⁶⁵⁰` (`hist650_k`, `agree650_k`).
  - `TauTrack/BSDLadder/Coeffs389/Proof.lean`: **`coeffs389 : Coeffs389`** (base `B = 2¹⁸⁷`; `eS_mod`: `B⁶⁵¹ ∣ eS`; `mS_lt`: the `ℓ¹` bound is below `B`), and without hypotheses **`rel389`**, **`traces389`** (Eichler–Shimura for 389a1), **`coeff_eq_LFunction_389a1`** (modularity: `aₙ(f) = aₙ(E)` for every `n`), **`analyticOrderNatAt_eq_finrank_389a1`** and **`analyticOrderNatAt_eq_two_389a1`** (every continuation of `L(E, s)` to an open set containing 1 vanishes there to order exactly `2 = rank E(ℚ)`).
  - Generator: `scripts/numerics/coeffs389_lean.py` (also checks the identity in exact arithmetic).
  - No named inputs. `Coeffs389` was the last hypothesis of the 389a1 strand (1.154, 1.161, 1.190 and `Traces389Feasibility.lean`).
- **Statement.** The rank clause of the Birch–Swinnerton-Dyer conjecture for the curve of rank 2 and conductor 389, with modularity proved inside the corpus: the newform is a combination of theta series of 22 quaternary lattices, the parametrisation `X₀(389) → E` is a weight-20 identity among them, Sturm's bound reduces it to 651 coefficients, and the kernel checks those by one evaluation.
- **Classical link.** Kronecker's substitution (1882) for polynomial identities; Sturm (1987); Eichler (1954), Shimura (1958), Honda (1968) for the passage from the parametrisation to the traces; the rank 2 and the vanishing of `L(389a1, s)` to order 2 go back to Mestre and to Buhler–Gross–Zagier (1985) for the method. The link made here: an `ℓ¹` bound in the place of a degree bound makes Kronecker's substitution sound for truncated power series, so a Sturm-bound check of any polynomial identity among theta series costs two integer facts.
- **Could parallel.** Any hypothesis of the corpus that is a finite coefficient identity between products of theta series or eta quotients (modular parametrisations at other levels, Hecke eigenform checks, Sturm-bound comparisons at higher level or weight).
- **Open.** The leading coefficient `L″(389a1, 1)/2` against regulator and periods; `Ш(389a1)`.

### 1.256 `Ш(11a1/ℚ)[p] = 0` at every prime inert in `ℚ(√−7)` or `ℚ(√−2)`: the Heegner points are divisible by no `n ≥ 3`, by an explicit height bound and a kernel sieve for integral points

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only), `TauTrack/Index11/`:
  - `HeightBound.lean`: for an integral Weierstrass equation, `H(2P)·gcd(F, G) = max(|F|, |G|)` with the homogenised duplication forms (`ptHeight_two_nsmul_some`); `DupBounds W ε n K` (three explicit inputs) gives `4h(P) − log(nε) ≤ h(2P) ≤ 4h(P) + log K`, hence **`naiveHeight_sub_le_canonicalHeight`**, **`canonicalHeight_le_naiveHeight_add`** (`|ĥ − h|` bounded by explicit constants, by the telescoping series for TauCeti's canonical height); `gcd_dvd_of_identities` (the gcd from two Bézout identities of degree 7); `DupBounds.pow_le_of_nsmul_eq`; `false_of_nsmul_eq_of_eq_or`.
  - `HeightBoundTwists.lean`: `dupBounds_twistModel_neg7` (`ε = 2¹⁰·7⁶·11⁵`, `n = 32`, `K = 16391873`), `dupBounds_twistModel_neg8` (`ε = 2²⁸·11⁵`, `n = 36`, `K = 27217921`).
  - `IntegralDescent.lean`: **`exists_intCast_eq_of_nsmul_eq_some`**: if `n • R` is an integral affine point then so is `R` (formal group at every prime).
  - `IntegralPoints.lean`: the integral points with `|x| ≤ 112944` on `E^{(−7)}` have `x ∈ {−96, 21, 36, 168}`, and with `|x| ≤ 151295` on `E^{(−8)}` have `x ∈ {−28, 16, 49, 1424}` (a sieve over 20 moduli, 14 blocks of `decide +kernel`, peak 4.3 GB).
  - `AllPrimes.lean`: **`nsmul_ne_twistPointNeg7`**, **`nsmul_ne_twistPointNeg8`**: `n • R ≠ T` for every `n ≥ 3` and every rational point `R`.
  - `ShaInert.lean`: `heegnerPoint_not_mem_nsmul`, `heegnerPointNeg8_not_mem_nsmul`; **`torsionBy_sha_curve11a2_eq_bot_of_inert`** and **`torsionBy_sha_curve11a2_eq_bot_of_mod`** (`p ≡ 3, 5, 6 mod 7` or `p ≡ 5, 7 mod 8`); **`birchSwinnertonDyer_curve11a2_of_sha_split`**: the Birch–Swinnerton-Dyer formula for 11a1 follows from `Ш[p] = 0` at the primes split in both fields.
  - Scripts: `scripts/numerics/height_bound_11a1_twists.py`, `scripts/numerics/integral_points_sieve.py`.
  - No named inputs in the `Ш[p]` theorems. The one hypothesis of the BSD restatement is `Ш[p] = 0` at the primes with `(−7/p) = (−8/p) = 1`.
- **Statement.** Kolyvagin's theorem in the corpus (`kolyvagin_11a1_Kneg7_unconditional` and its `−8` companion) needs, for each prime, that the Heegner point is not divisible by `p`. It was known for nine primes by separate certificates. It now holds for all primes at once, so `Ш(11a1/ℚ)[p]` vanishes on a set of primes of density 3/4.
- **Classical link.** Kolyvagin (1988, 1990); Gross–Zagier (1986) for the index; Silverman (1990) for the difference between the canonical and the naive height. The link made here: no Mordell–Weil generator and no regulator are needed. Since `2T` is integral, integrality descends to `2R`; the height bound makes the search finite; the doubling formula and torsion-freeness finish. The explicit constants come from Bézout identities for the duplication forms, not from Silverman's general bounds.
- **Could parallel.** The same four steps for the Heegner points of 37a1 and for any Heegner point with an integral multiple; the height comparison `DupBounds` is stated for every integral Weierstrass equation.
- **Open.** The split primes (Mazur's control theorem, or a third imaginary quadratic field: each new field with a Kolyvagin theorem removes the primes inert in it); `p = 11` (Tate uniformisation).

### 1.257 Level 43: the newform of 43a1 as a half-difference of theta series, modularity of 43a1, `L(43a1, 1) = 0`, and the orbital vanishing from the dual family

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only):
  - `Siegel/EvenQuatGramCusp.lean`: **`EvenQuatGram.halfDiffCusp`**: for two even quaternary Gram matrices of prime level `N`, `(θ_c − θ_d)/2` is a cusp form of weight 2 on `Γ₀(N)`, with its `q`-expansion (`qExpansion_halfDiffCusp_coeff`).
  - `BSDLadder/KroneckerTheta.lean`: `thetaZ`, `agree_thetaZ_of_boxPow`: the packed-histogram table of 1.255 for every `EvenQuatGram N`.
  - `BSDLadder/Newform43.lean`: **`newform43 : Newform 43 2`** with underlying form `(θ_{2,2} − θ_{2,3})/2` in the notation of `PrimeLevelDuality/Level43.lean`; `frickeSign_newform43 = 1`, `odd_analyticRank_newform43`, **`L_newform43_one : L(f₄₃, 1) = 0`**.
  - `BSDLadder/X0FortyThreeShells.lean`, `X0FortyThreeCurve.lean`: **`rel43`**, the weight-20 identity `4h² = φ²·F·(4G³ + 4G²F + F³)` in `ℤ⟦q⟧` (`x = G/F`, `y² + y = x³ + x²`), by a Kronecker certificate to `q⁷³` and Sturm's bound in `M₂₀(Γ₀(43))`.
  - `BSDLadder/Curve43a1.lean`, `Traces43Honda.lean`: **`traces43`**, **`modularity_E43Q`** (`a_n(E) = a_n(f₄₃)` for all `n`), `LFunction_E43Q_eq_halfDiff`, `exists_isContinuationOn_univ_E43Q`.
  - `BSDLadder/Analytic43.lean`: **`continuation_E43Q_one_eq_zero`**, `analyticOrder_odd_E43Q`: every continuation of `L(43a1, s)` vanishes at 1 to odd order.
  - `GrossZagier/OrbitalBocherer43.lean`: **`orbitalBochererSum43a_eq_zero`** (the level-43 form of `orbitalBochererSum37a_eq_zero`), `orbitalSum_bilinear_eq_zero`.
  - Generator: `scripts/numerics/level43_lean.py`. No named inputs.
- **Statement.** The anti-invariant vector of the dual family at level 43 (1.253) is a newform: its theta combination is the eigenform of 43a1, the curve is parametrised by theta series of the same lattices, and the vanishing of the class-weighted orbital sums is a statement about that form.
- **Classical link.** Eichler's basis problem at prime level; Honda (1968); Gross (1987) for the class-weighted sums. The link made here: the sign of the functional equation, the central zero and the orbital vanishing all come from the one permutation `w` of the classes.
- **Could parallel.** Levels 53 and 61 (the dual families exist, 1.253); any prime level with a one-dimensional anti-invariant space.
- **Open.** `rank 43a1(ℚ) = 1` and the order of vanishing exactly 1; the Siegel-form version of the orbital statement (at level 37 it uses lattices specific to that level).

### 1.258 37b1: modularity by a theta parametrisation of `X₀(37) → 37b1`, `L(37b1, 1) > 0`, and the datum of the tower

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only):
  - `BSDLadder/X0ThirtySevenBShells.lean`, `X0ThirtySevenBCurve.lean`: **`rel37b`**, the weight-20 identity `4h² = (θ_A − θ_B)²·F·(4G³ + 4G²F − 92GF² − 199F³)` in `ℤ⟦q⟧`, with `F`, `G` quadratic in the theta series of `gramA`, `gramB`, `gramC` and `x = G/F`; Kronecker certificate to `q⁶³`, Sturm in `M₂₀(Γ₀(37))`.
  - `BSDLadder/EichlerShimura37b.lean`: `curve37b1 = [0, 1, 1, −23, −50]`, **`traces37b`** (every prime), **`modularity_37b1`**, `eq_L_cusp37b_one`, `exists_isContinuationOn_univ_E37bQ`.
  - `BSDLadder/Rank37bValue.lean`: `frickeSign_newform37b = −1`; `f_b(it) > 0` for all `t > 0`; **`L_cusp37b_one_re_pos`**.
  - `GrossZagier/SiegelMetaplecticBSD37b.lean`: **`datum37b1`**, `continuation_E37bQ_one`, **`analyticOrderAt_E37bQ`** (order 0 at `s = 1`), `matchesTateBSD_37b1_iff`.
  - Generator: `scripts/numerics/x0_37b_lean.py`. No named inputs.
- **Statement.** The second curve of conductor 37 is now attached to its newform inside the corpus, and the tower statement `siegelMetaplecticBSD_37b1` has a curve: the central value is real, positive, and equal to the value at 1 of every continuation of `L(37b1, s)`.
- **Classical link.** Mazur–Swinnerton-Dyer (1974) for `X₀(37)` and its two quotients; Honda (1968). The link made here: `x·F` lies in the six-dimensional span of products of the three theta series although that span is a proper part of `M₄(Γ₀(37))`; positivity on the imaginary axis from the Fricke relation and `4π² > 37`.
- **Could parallel.** Positivity of central values for other forms with Fricke sign `−1` and small level (the argument needs `4π² > N`).
- **Open.** `rank 37b1(ℚ) = 0` by descent (the 3-isogeny), which would give the rank clause as for 11a1 and 37a1.

### 1.259 Prime level in general: newform, parametrisation, Honda's route and modularity from two tables; levels 53 and 61

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only):
  - `BSDLadder/PrimeLevelNewform.lean`: `PrimeLevel.TableEigen N` (a cusp form on `Γ₀(N)`, a coefficient table, the Hecke relations below a Sturm cutoff) gives **`TableEigen.newform : Newform N 2`**, its Fricke sign, root number, odd analytic rank and `L(f, 1) = 0` when `a_N = −1`.
  - `BSDLadder/ThetaParam.lean`: `ThetaParam.Table`, **`ThetaParam.rel`**: the weight-20 identity `4h² = φ²·F·(4G³ + b₂G²F + 2b₄GF² + b₆F³)` for any prime `N` from two kernel checks.
  - `BSDLadder/HondaParamGeneral.lean`: **`HondaParam.frobeniusTrace_eq_of_param_gen`**, `frobeniusTrace_eq_of_rel`: Honda's route for an arbitrary Weierstrass equation over `ℤ` (the earlier lemma needed `a₁ = 0`, `a₃ = 1`), by a change of variables over `ℤ_p`.
  - `BSDLadder/PrimeLevelCurve.lean`: **`PrimeLevel.modularity_of_rel`**, `frobeniusTrace_eq_coeff`, the continuation statements.
  - Level 53 (`Theta53`, `Newform53`, `X0FiftyThree`, `Modularity53`, `GrossZagier/OrbitalBocherer53`): **`newform53`**, **`rel53`**, **`modularity_E53Q`** for `53a1 = [1, −1, 1, 0, 0]`, `continuation_E53Q_one_eq_zero` with odd order, **`orbitalBochererSum53a_eq_zero`**.
  - Level 61 (`Theta61`, `Newform61`, `X0SixtyOne`, `Modularity61`, `GrossZagier/OrbitalBocherer61`): the same for `61a1 = [1, 0, 0, −2, 1]`.
  - Generator: `scripts/numerics/level53_61_lean.py`. No named inputs.
- **Statement.** With 1.257, the anti-invariant vector of the dual family is a newform in Lean at each of 43, 53, 61, and its curve is parametrised by theta series of the same lattices. After the general files, a new prime level is data: Gram matrices, the combination `G`, the curve.
- **Classical link.** Eichler's basis problem; Honda (1968); Mestre's method of graphs for the tables. The link made here: at 43, 53 and 61, `G = x·F` lies with integer coefficients in the span of the products `θ_iθ_j` of a single row of the family, although that span is a proper part of `M₄(Γ₀(N))` (9 of 12, 12 of 15, 12 of 17 dimensions).
- **Could parallel.** Every prime level whose curve of sign `−1` has an anti-invariant vector of dimension one; composite squarefree level once Eichler orders are in the family (the paper's Question 4).
- **Open.** Order of vanishing exactly 1 and the ranks at 43, 53, 61; why `x·F` lies in the theta-product span.

### 1.260 Levels 17 and 19: the newform as a half-difference of two theta series, modularity of 17a1 and 19a1, `L(E, 1) > 0`

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only), `TauTrack/BSDLadder/`:
  - General: `NewformHalfDiff.lean` (`HalfDiffData N`, its `newform`, Fricke sign, Hecke relations); `GenusOneTheta.lean` (`Rel gA gB P`, the weight-28 identity `4h² = φ²·F·(4G³ + b₂G²F + 2b₄GF² + b₆F³)` with `F = φ³`, by a Kronecker certificate and Sturm); `GenusOneHonda.lean` (`GenusOneCurve`: traces, modularity, continuation); `GenusOnePositive.lean` (`HalfDiffPositive`: `f(it) > 0`, `L(f, 1)` real and positive); `GenusOneRankZero.lean`.
  - Level 19 (`Theta19`, `X0Nineteen`, `Curve19a1`): **`newform19`**, `frickeSign_newform19 = −1`, **`rel19`**, **`traces19`**, **`modularity19`** for `19a1 = [0, 1, 1, −9, −15]`, **`L_cusp19_one_pos`**, `analyticOrderAt_E19Q` (order 0), `analyticRank_newform19 = 0`.
  - Level 17 (`Theta17`, `X0Seventeen`, `Curve17a1`): the same for `17a1 = [1, −1, 1, −1, −14]`.
  - Generator: `scripts/numerics/genus_one_theta_lean.py`. No named inputs.
- **Statement.** At the two prime levels of genus one with class number 2, the cusp form is `(θ_A − θ_B)/2` for the two classes of a maximal order, and the curve is `X₀(p)` parametrised by `x = G/φ³`, where `G` uses the Rankin–Cohen bracket `W = θ_A·ϑθ_B − θ_B·ϑθ_A` in addition to products of the two theta series.
- **Classical link.** Eichler; Ligozat (1975) for `X₀(17)`, `X₀(19)` as elliptic curves; Honda (1968). The link made here: two theta series do not span enough in weight 6, and the one missing direction is their bracket.
- **Could parallel.** The remaining genus-one prime level, 11, by the same files (it is in the corpus by Fricke's coordinates); levels of genus one and composite level once Eichler orders are in the family.
- **Open.** `rank E(ℚ) = 0` for 17a1 and 19a1 by descent (rational torsion `ℤ/4`, `ℤ/3`), which gives their rank clauses; the degree of the parametrisation is cited, not proved. (Update 15 Dec 2026: rank 0 by descent, 1.286; strong BSD for both, 1.288.)

### 1.261 Tunnell's classes `n ≡ 1 (mod 8)` and `n = 2m`, `m ≡ 1 (mod 4)`: the orders of level 32 when 2 ramifies, and the central values from one trace identity each

- **Status.** Partly in Lean (14 Dec 2026; standard axioms only), `TauTrack/GrossZagier/`:
  - `TunnellClassesOrders.lean`: the orders `S = ℤ[i] + 4𝒪_H` and `U = ℤ[i+j] + 4𝒪_H` of the Hurwitz quaternions (`ordS`, `ordU`), their class ideals and five `Gram32` structures; **`formS32_eq`** `(θ_S − θ_ab)/4 = η(4z)²η(8z)²`, **`formU32_eq`** `(θ_U − θ_J)/2 = η(4z)²η(8z)²`; the counts **`two_mul_coeff_tunnellSeries_one_eq_embS`** (`2a(n) = N₀₀ − N₁₁`) and **`two_mul_coeff_tunnellSeries_two_eq_embU`** (`2b(m) = N₀ − N₁`): Tunnell's ternary counts are differences of embedding numbers of one order by type at 2.
  - `TunnellClassesCentral.lean`: **`tunnell_waldspurger_mod8_eq_1_of_traceHeight`** `√n·L(f₃₂, 1)·L(f₃₂ ⊗ χ_{−4n}, 1) = (π²/2)·⟨f₃₂, f₃₂⟩·a(n)²` and **`tunnell_waldspurger_even_of_traceHeight`** `√(2m)·L(f₃₂, 1)·L(f₃₂ ⊗ χ_{−8m}, 1) = π²·⟨f₃₂, f₃₂⟩·b(m)²`.
  - **Named inputs, not proved:** `TraceHeightS n` and `TraceHeightU m`: the trace from `Γ₀(32|D|)` to `Γ₀(32)` of `Θ_K·E₁^{(32, D)}` equals an explicit combination of the theta series of the classes weighted by the embedding numbers. Each is an equality of two forms in `M₂(Γ₀(32))`; neither names an `L`-value or Tunnell's count. Checked in floating point at twelve discriminants (`scripts/numerics/tunnell_classes_trace.py`, deviation below `10⁻¹¹`); at `n = 1`, `m = 1` they are the cases `D = −4`, `−8`.
  - Exact computations for all squarefree `n ≤ 520` (class sets, type numbers, Brandt eigenspaces, cycles): `scripts/numerics/tunnell_classes_*.py`. Account: `docs/TUNNELL-CLASSES-1-2.md`.
- **Statement.** For `n ≡ 3 (mod 8)` Gross's method uses two orders exchanged by an involution. When 2 ramifies in `ℚ(√−n)` there is one order (type number 1), and Tunnell's count is the difference of its embedding numbers by local type at 2; the formula has the same shape, with the same constant for odd `n`.
- **Classical link.** Tunnell (1983); Gross (1987); Waldspurger (1981); the factor `1/2` against Gross's formula is of the kind in Cai–Shu–Tian (2014) (recalled, not re-derived). The link made here: `petersson_trace_eq_central_L_product` has no coprimality hypothesis, and when `2 ∣ D` the Eisenstein factor is `32·Θ_K(32z)` with no Möbius term.
- **Could parallel.** `f₆₄` over `ℚ(√−2n)` (the order `ℤ[√−m] + 4(1+i)𝒪_H` carries it with multiplicity 2).
- **Update (14 Dec 2026, later).** `TunnellClassesWitness.lean`: the named inputs hold at `n = 1`, `m = 1` (`traceHeightS_one`, `traceHeightU_one`), and each is equivalent to nine coefficient identities (`traceHeightS_iff_coeff`, `traceHeightU_iff_coeff`). `TunnellClassesTwoPart.lean`: the 2-part of the trace for general level and discriminant, **`qExpansion_traceMF_thetaKE1Prod_coeff_mul`** (`tr_{N|D| → Nq₁}(Θ_K·E₁) = N·Θ_K(z)·Θ_K(ez)`), with the instances `qExpansion_traceTwo_S_coeff`, `qExpansion_traceTwo_U_coeff`. `TunnellClassesReduced.lean`: the named inputs are reduced to `TraceOddS n`, `TraceOddU m` (the trace from `Γ₀(32n₀)` to `Γ₀(32)` of the explicit form `32·Θ_K(z)·Θ_K(8z)`, resp. `32·Θ_K(z)·Θ_K(4z)`), and with the norm of 1.262 the formulas carry their constants: **`tunnell_central_value_mod8_eq_1_of_traceOdd`** `L(f₃₂ ⊗ χ_{−4n}, 1) = a(n)²·ϖ/(4√n)`, **`tunnell_central_value_even_of_traceOdd`** `L(f₃₂ ⊗ χ_{−8m}, 1) = b(m)²·ϖ/(2√(2m))`; `L_twist_eq_zero_iff_of_traceOddS`, `…U`.
- **Open.** The odd part of the trace (the corpus's `localTraceSum` assumes the level prime to the modulus of `χ_D`; here they share the prime 2) and the coefficient side (the coefficients of the weighted theta combination as a genus sum); then the congruent-number criterion in these classes. For even `n` the curve `y² = x³ − 4m²x` has `2¹² ∣ Δ`, so its minimality at 2 needs a direct argument.

### 1.262 The Petersson norm of `f₃₂` and Tunnell's formula with its constant: `L(E_n, 1) = a(n)²·ϖ/(4√n)` for squarefree `n ≡ 3 (mod 8)`

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only; no named inputs), `TauTrack/CentralValue32/`:
  - `ThetaTrace.lean`: **`qExpansion_traceMF_thetaKE1Prod_coeff`**: for a fundamental `D < 0` and `N = e·|D|` whose primes all divide `D`, with `[Γ₀(N) : Γ₀(N|D|)] = |D|`, the trace of `Θ_K·E₁^{(N, D)}` to level `N` is `N·Θ_K(z)·Θ_K(ez)` (coefficientwise).
  - `PeterssonNorm.lean`: **`peterssonNorm_eta32`** `⟨f₃₂, f₃₂⟩ = ϖ²/(8π²)`.
  - `TunnellConstant.lean`: **`tunnell_central_value_mod8_eq_3`** `L(f₃₂ ⊗ χ_{−n}, 1) = a(n)²·ϖ/(4√n)`; **`L_congruentCurve_one`**: the same for any continuation of the `L`-series of `E_n : y² = x³ − n²x`; the period forms (`Ω = 2ϖ`, `⟨f, f⟩ = Ω²/(32π²)`); `L_twist_eta32_div_L_eta32`; the values `L(E₃, 1) = ϖ/√3`, `L(E₁₁, 1) = ϖ/√11`, `L(E₁₉, 1) = ϖ/√19`.
  - `TwistEight.lean`: **`L_twistChiD_neg_eight_eta32`** `L(f₃₂ ⊗ χ₋₈, 1) = ϖ/(2√2)`.
  - Script: `scripts/numerics/petersson_norm_32.py` (exact tables; `mpmath` checks of the values).
- **Statement.** Tunnell's formula for `n ≡ 3 (mod 8)` (1.250, 1.256) was an identity between `√n·L(f, 1)·L(f ⊗ χ_{−n}, 1)` and `⟨f, f⟩·a(n)²`; with `L(f, 1) = ϖ/4` and the norm it is the classical formula with Tunnell's constant `β = ϖ`. The norm comes from the corpus's own Rankin–Selberg theorem at `D = −4`: there `f ⊗ χ₋₄ = f`, the Eisenstein factor is `32·Θ(32z)`, the trace is `32·Θ(z)Θ(8z)`, and `32·Θ(z)Θ(8z) − 4f₃₂` is a `T₅`-eigenform of eigenvalue 6 (Sturm, nine coefficients), hence orthogonal to `f₃₂`.
- **Classical link.** Tunnell (1983), by Shimura's correspondence and Waldspurger; the value of the norm is also `L(ψ², 2)/π²` (Rankin, Shimura) for the Hecke character `ψ` of `ℤ[i]`. The links made here: the proof of the formula is Gross's method on a definite quaternion order together with Rankin–Selberg, with no half-integral weight; and `petersson_trace_eq_central_L_product` applies at `D = −4` because it has no coprimality hypothesis, so the self-twist turns it into an equation for the norm.
- **Could parallel.** The same self-twist at 27 (`D = −3`) and 36, 49 for the other CM newforms; the classes `n ≡ 1, 2 (mod 8)` (1.261), where `qExpansion_traceMF_thetaKE1Prod_coeff` gives the cases `n = 1`, `m = 1` of the named trace identities.
- **Open.** The curve form at `D = −8` (`y² = x³ − 4x`); Tunnell's criterion as an equivalence with the rank under BSD is already 1.250.

### 1.263 The Schottky form in every degree: `J⁽²⁾ = 0` by a power-sum identity, `J⁽ⁿ⁾ ≠ 0` for `n ≥ 4`; `L(Δ, n) > 0` at every critical integer

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only; no `decide +kernel`):
  - `Hub/SchottkyGenusTwo.lean`: in every degree `n`, with `theta2 Z α = Σ_{p ≡ α (2)} exp(πi·pᵀZp/2)` and `powerSum k X = Σ_{e, s} (Σ_α (−1)^{s·α} X_α X_{α+e})^k`: **`two_pow_mul_siegelTheta_e8`** `2ⁿ·Θ_{E₈} = powerSum 4`, **`two_pow_mul_siegelTheta_d16`** `2ⁿ·Θ_{D₁₆⁺} = powerSum 8`, **`four_pow_mul_schottkyForm`** `4ⁿ·J⁽ⁿ⁾ = (powerSum 4)² − 2ⁿ·powerSum 8`. In degree 2: `powerSum_four_sq_fin_two` (a polynomial identity in four variables, by `ring`), hence **`schottky_fin_two_eq_zero`**, `schottky_eq_zero_of_card_eq_two`, `thetaAgree_two`: the degree-2 theta series of `E₈ ⊕ E₈` and `D₁₆⁺` agree, with no hypothesis. Corollaries: `isCusp_schottky_three` (no hypothesis), and the statements of `S47/SchottkyCusp` with `NoCuspForms (Deg 1) 8` removed.
  - `Hub/SchottkyAllDegrees.lean`: **`schottky_ne_zero_of_card`** `J⁽ⁿ⁾ ≠ 0` whenever `n ≥ 4`; `not_isCusp_schottky_deg` (`J⁽ⁿ⁾` is not a cusp form for `n ≥ 5`); `not_forall_noCuspForms`.
  - `ShimuraKohnen/DeltaCriticalValuesPos.lean`: **`LΔ_pos`** `L(Δ, n)` is real and positive for every integer `1 ≤ n ≤ 11`; `ΛΔ_pos`, `LΔ_ne_zero`. The value at 3 comes from `⟨Δ, Δ⟩ = (225/2048)·Λ(Δ, 2)·Λ(Δ, 3)` and `Λ(Δ, 2) > 0`; the others from the period relations and the functional equation.
  - Script: `scripts/numerics/schottky_genus2_enumerator.py`.
- **Statement.** Both lattices are Construction A of one family of codes, `d_{2k}⁺`, and a character sum over `(ℤ/2)ⁿ` turns their theta series in every degree into power sums of the same quadratic expressions `Q_{e,s} = Σ_α (−1)^{s·α} X_α X_{α+e}` in the second-order theta constants. `J⁽ⁿ⁾` is then one explicit polynomial in those constants in every degree: identically zero as a polynomial for `n ≤ 2`, non-zero as a polynomial for `n = 3` (471 monomials, script), where it vanishes only on the thetanulls.
- **Classical link.** Witt (1941); Igusa, Kneser (1967) for degree 3; Runge and Duke for the code side (citations from memory). The link made here: `E₈` is taken as `D₈⁺` (TauCeti's `typeE₈IsometryD8Plus`), so that no enumeration over pairs of codewords is needed; and `L(Δ, 3) > 0` from the Petersson norm rather than from a numerical bound.
- **Could parallel.** `J⁽³⁾ = 0` from `four_pow_mul_schottkyForm` at `n = 3` and Riemann's quartic relation among the eight second-order constants; Niemeier pairs with equal theta series in low degree by the same power sums.
- **Open.** None; `J⁽³⁾ = 0` and the addition formula are 1.268.

### 1.264 Unramified cocycles at good reduction are coboundaries; Kolyvagin's argument without inertness; `Ш(11a1/ℚ)[p] = 0` for every prime `p ≠ 11`

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only; no named inputs):
  - `TauTrack/Unramified/`: `Approximation`, `FormalFiltration`, `GradedHilbert90`, `KernelOfReduction` (norm-zero points in the kernel of reduction under a cyclic group, by successive approximation along the formal-group filtration with additive Hilbert 90 on the graded pieces); `FiniteField`, `Lang` (**`exists_eq_frobenius_sub_of_cyclicNorm_eq_zero`**: on an elliptic curve over a finite field, a point of norm zero is `Φb − b`, from TauCeti's Lang isogeny); `GoodReduction` (**`exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_good`**); `Cohomology` (**`isCoboundary₁_of_unramified_of_good`**: a continuous cocycle of `G_L` in `E(L̄)` that vanishes on an open normal subgroup containing inertia is a coboundary, for `E` of good reduction over a local field `L` with `2 ≠ 0`, in any residue characteristic).
  - `Kolyvagin/UnramifiedGood.lean`: **`DescentDatum.pointRes_classQ_eq_zero_of_unramified_good`**. `Kolyvagin/Main.lean`: the local condition above `p` is now the predicate `DescentClassesVanishAt W p w`; the chain is proved from it (`kolyvagin_selmer_eq_span_of_local`, `kolyvagin_over_rat_of_sign_neg_one_of_local`, `…_sign_one_of_local`), and the earlier inert statements are kept as corollaries (`descentClassesVanishAt_of_inert`). `Kolyvagin/MainGood.lean`: `descentClassesVanishAt_of_good`, the chain `…_of_good` with good reduction above `p` in place of inertness. `Kolyvagin/SelmerAwayClass.lean`.
  - `Index11/ShaAllPrimes.lean`: **`torsionBy_sha_curve11a2_eq_bot`** `(hp : p.Prime) (hp11 : p ≠ 11) : Ш(11a1/ℚ)[p] = 0`; **`birchSwinnertonDyer_curve11a2_of_sha_eleven`**: BSD for 11a1 from `Ш[11] = 0` alone; `torsionBy_sha_curve11a2_eleven_eq_bot_of_local`: `Ш[11] = 0` from the local condition at the two places of `ℚ(√−7)` above 11.
- **Statement.** Kolyvagin's classes over a ring class field `K[f]` are unramified at the places above `p` when `p ∤ f`. The inert case used that the local Galois group fixes `K[f]` outright; in general the restricted cocycle is inflated from an unramified cyclic extension and `H¹(Gal(L_n/L), E(L_n)) = 0` at good reduction. The one field `ℚ(√−7)` then serves every prime `p ≠ 2, 5, 11`; 2 and 5 were already theorems.
- **Classical link.** Lang (1956) for `H¹(𝔽_q, E) = 0`; the vanishing of unramified classes at good reduction is standard (Mazur 1972; Milne, *Arithmetic Duality Theorems*, Chapter I §3; both recalled); Kolyvagin (1988), Gross (1991). The link made here: in the corpus's chain the inertness hypothesis was used in exactly one place, and the replacement is proved from TauCeti's Lang isogeny and formal-group filtration by a cyclic norm-zero statement `Na = 0 ⇒ a = Φb − b`, with no group-cohomology long exact sequences.
- **Could parallel.** The same replacement in the 37a1 statements (`kolyvagin_over_rat_of_sign_one`); any curve and field once a Heegner system is given.
- **Open.** None; `p = 11` is 1.266.

### 1.265 11a1 over `ℚ(√−19)` and `ℚ(√−43)`: Heegner points, minus parts that are twice a generator, the four-field statement

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only): `Heegner/Level11Neg19.lean`, `Level11Neg43.lean` (the Heegner points of discriminants −19, −43 on `X₀(11)` in Fricke's coordinates), `Heegner/Level11HeegnerFields.lean` (generic `heegnerBaseOfForm`; `kolyvagin_11a1_Kneg19_unconditional`, `…_Kneg43_…`), `Index11/{FieldsNeg19Neg43, MinusPartFields, HeightBoundFields, IntegralPointsNeg19, IntegralPointsNeg43, IntegralPointsNeg172, AllPrimesNeg19, AllPrimesNeg43, ShaInertNeg19, ShaInertFields}.lean`: **`torsionBy_sha_curve11a2_eq_bot_of_inert_four`**, `birchSwinnertonDyer_curve11a2_of_sha_split_four'`. Scripts: `scripts/numerics/heegner_level11_fields.py`, `height_bound_11a1_fields.py`. One existing file changed: three declarations of `Heegner/Level11HeegnerSystem.lean` are no longer `private`.
- **Statement.** The Heegner points are `(4ω − 9, 4ω + 35)` over `ℚ(√−19)` and `(8ω + 49, −88ω − 303)` over `ℚ(√−43)`. Their minus parts on the twists are not integral, `(1065/4, 33517/8)` and `(769209/16, 675794317/64)`, but each is `2G` with `G` an integral point (`(−171, −3971)` on `E^(−19)`; `(−2967, −20339)` on the model of `E^(−43)` with `D = −172`), and `G` is divisible by no `n ≥ 2` by a height bound on the minimal model and a sieve for integral points.
- **Classical link.** Gross–Zagier and Kolyvagin; the index of the Heegner point is 2 for these two fields in the tables (recalled). After 1.264 the result at inert primes is a second proof; what stays of independent use is the index statement itself: the Heegner point over each of the four fields is divisible by no `n ≥ 3`.
- **Could parallel.** `ℚ(√−35)`, `ℚ(√−39)`, … for the same curve; the index 2 as the product of the Manin constant and Tamagawa data in Gross–Zagier's formula.
- **Open.** None for this entry.

### 1.266 `Ш(11a1/ℚ)[11] = 0` at split multiplicative reduction; the Birch–Swinnerton-Dyer statement for 11a1 with no hypotheses

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only; no named inputs):
  - `Unramified/Node.lean`: **`exists_pow_eq_mul_of_prod_pow_eq_one`** (Hilbert 90 for `kˣ`, `k` finite, from cyclicity) and `exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_node`: on the non-singular points of a split nodal cubic over a finite field (Tau Ceti's `nodeAddEquiv` to `kˣ`), a point of norm zero is `πc − c`.
  - `Unramified/SplitNode.lean`: the same for `E₀(L_n)`, the points of non-singular reduction over an unramified extension (the kernel of reduction as in 1.264, which never used good reduction), and `m·a = σb − b` for every norm-zero `a ∈ E(L_n)`, `m = [E(L_n) : E₀(L_n)] ≤ max(4, v(Δ_min))` (Tau Ceti's `index_nonsingularReduction_baseChange_le_of_isUnramified`).
  - `Unramified/Cohomology.lean` (refactored): `isCoboundary₁_of_unramified_of_norm`: an unramified cocycle `c` with `p·c` a coboundary and `m·a = σb − b` for norm-zero `a`, `gcd(m, p) = 1`, is a coboundary; 1.264's theorem is the case `m = 1`. `Unramified/CohomologySplitNode.lean`: **`isCoboundary₁_of_unramified_of_splitNode`** for primes `p > max(4, v(Δ_min))`. `Kolyvagin/UnramifiedSplitNode.lean`: the bridge to descent data (`p·D.Q g = gP − P`).
  - `Index11/ShaEleven.lean`: `descentClassesVanishAt_curve11a2_eleven` (over any quadratic field: `v_w(11⁵) ≤ 10 < 11`, the model is minimal at `w`, the reduction has the node `(5, 5)` with rational tangents `±5`); **`torsionBy_sha_curve11a2_eleven_eq_bot`**; **`torsionBy_sha_curve11a2_eq_bot_of_prime`** `Ш(11a1/ℚ)[p] = 0` for every prime `p`; **`birchSwinnertonDyer_curve11a2 : (curve11a2.baseChange ℚ).BirchSwinnertonDyer`**.
- **Statement.** Tau Ceti's `BirchSwinnertonDyer` for a curve is: the order of vanishing at 1 equals the rank, and, when `Ш` is finite, the leading coefficient equals the BSD quotient. For 11a1 the rank is 0, `L(E, 1) = Ω/5`, and the second clause reduces to `#Ш = 1`, which follows from `Ш[p] = 0` at every prime. The ladder that led here: `Ш[2]` by the isogeny to 11a3, `Ш[5]` by 5-descent, the Heegner point over `ℚ(√−7)` and its index, surjectivity of `ρ̄_p` for `p ≠ 5`, Kolyvagin's descent, and the local conditions of 1.264 and this entry.
- **Classical link.** Kolyvagin (1988); Gross–Zagier (1986); Rubin and Kolyvagin for the first examples of finite `Ш`; the local statement is `H¹_{unr}(K_w, E) ≅ H¹(𝔽, Φ)` with `Φ` the component group (recalled; Milne, *Arithmetic Duality Theorems*, I.3). The link made here: the component group enters only through the index bound `[E : E₀] ≤ max(4, v(Δ))`, and the argument is again a norm-zero statement on cyclic unramified layers, so the prime `p = 11` of bad reduction needs no Tate uniformisation and no height bound.
- **Could parallel.** Every curve with a Heegner system and `p` larger than the Tamagawa numbers at multiplicative places; 37a1 once its Heegner system is in Lean.
- **Open.** None; `Ш = 0` as a group is 1.267.

### 1.267 `Ш(11a1/ℚ) = 0`: `H¹` of a compact group with discrete coefficients is torsion; the leading-coefficient clause with no finiteness hypothesis

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only; no named inputs):
  - `Unramified/H1Torsion.lean`: `index_nsmul_eq_d0_of_forall_mem_eq_zero` (a cocycle vanishing on a subgroup `U` of finite index has `[G : U]·c = d⁰(−Σ_{G/U} c)`); **`isAddTorsion_H1`**: for a compact topological group `G` and a discrete `G`-module `M`, the explicit `H¹(G, M)` is a torsion group (compactness alone suffices; the stabiliser of a locally constant cocycle under right translation is an open subgroup).
  - `Index11/ShaTrivial.lean`: `eq_bot_of_torsionBy_prime_eq_bot` (a subgroup of a torsion group with no `p`-torsion for any prime is trivial); **`sha_curve11a2_eq_bot : (curve11a2.baseChange ℚ).sha = ⊥`**; `finite_sha_curve11a2` (an instance), `natCard_sha_curve11a2`; **`L_curve11a2_one_eq_bsdQuotient`**, **`leadingCoeff_curve11a2_eq_period_div_five`**: for every continuation `F` of the `L`-series, `F(1) = Ω/5 =` the BSD quotient, with no hypothesis on `Ш`.
- **Statement.** With 1.264 and 1.266: for 11a1 the rank is 0, `Ш = 0`, and `L(E, 1) = Ω·c₁₁·#Ш/#E(ℚ)²_tors = Ω/5`. Both clauses of Tau Ceti's `BirchSwinnertonDyer` hold with nothing assumed.
- **Classical link.** Kolyvagin (1988) with Gross–Zagier (1986) give finiteness of `Ш` in analytic rank 0 and 1; for 11a1 the full formula is in the literature through explicit descents at the remaining primes (recalled; no single reference checked here). The link made here: none beyond 1.264 and 1.266; this entry is the assembly.
- **Could parallel.** 37a1 (rank 1) needs the Heegner system at level 37 and the height of the generator; 17a1, 19a1 need a Heegner point and its index.
- **Open.** None.

### 1.268 `J⁽³⁾ = 0`: the degree-16 relation among second-order theta constants of genus 3; Schottky's form in degree 4 is a non-zero cusp form

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only; no named inputs; no kernel checks), `TauTrack/Hub/`:
  - `SchottkyGenusThreeTheta.lean`: **`thetaChar_sq`**: in every degree, `θ[a; b](Z)² = Q_{a,b}(X(Z))` (the addition formula, by `(m, m′) ↦ (m + m′ + a, m − m′)`).
  - `SchottkyGenusThreeRelation.lean`: **`riemann_three_term`** `r₁ = r₂ + r₃` in degree 3, each `r_i` a product of four thetanulls (`θ[000; 0**]`, `θ[000; 1**]`, `θ[100; 0**]`), proved as an identity of lattice sums over `ℤ^{4×3}` by two row permutations, one sign change and one Hadamard substitution `M ↦ (HM − 1 ⊗ e₁)/2`.
  - `SchottkyGenusThreePoly.lean`: **`powerSum_schottky_fin_three`** `(ΣQ⁴)² − 8·ΣQ⁸ = −336·(A² + B² + C² − 2AB − 2AC − 2BC)` with `A = r₁²`, `B = r₂²`, `C = r₃²` as products of four `Q`; checked in nine variables `a_i, b_i, ω` with `ω² = Π(a_i² − b_i²)` (one `linear_combination`), never in the eight theta constants.
  - `SchottkyGenusThree.lean`: **`schottky_fin_three_eq_zero`**, `thetaAgree_three`; **`exists_cusp_ne_zero_four : (schottky (Deg 3)).IsCusp ∧ schottky (Deg 3) ≠ 0`**; `schottky_fin_eq_zero_iff : schottky (Fin g) = 0 ↔ g ≤ 3`; `isCusp_and_ne_zero_schottky_deg_iff` (a non-zero cusp form exactly in degree 4); `not_noCuspForms_four`.
  - Script `scripts/numerics/schottky_genus3_relation.py`; account `docs/SCHOTTKY-GENUS-THREE.md`.
- **Statement.** With 1.263, `4ⁿ·J⁽ⁿ⁾` is the polynomial `(ΣQ⁴)² − 2ⁿ·ΣQ⁸` in second-order theta constants. In degree 3 it is `−336` times the rationalisation `Π(r₁ ± r₂ ± r₃)` of Riemann's relation, so it vanishes on `ℍ₃`. The theta series of `E₈ ⊕ E₈` and `D₁₆⁺` therefore agree in degrees 1, 2, 3 and differ from degree 4 on, and `J⁽⁴⁾` is a non-zero element of `ker Φ` in weight 8: Schottky's form. No statement about `S₈(Γ₂)` or `S₈(Γ₃)` is used.
- **Classical link.** Witt (1941); Igusa, Kneser (1967) for degree 3; Igusa (1981) for `J⁽⁴⁾` as Schottky's relation (all recalled). The links made here: the 36 non-zero `Q` fall into nine quadruples, each the `(ℤ/2)²`-Hadamard transform of a vector `(a, b, c, ·)` with `c² = a² − b²`, which turns the degree-16 identity in eight variables into a short identity in nine; and the three-term relation is the degree-3 case of the lattice-sum identity behind Jacobi's `θ₃⁴ = θ₂⁴ + θ₄⁴` (triality of `D₄` on four rows).
- **Could parallel.** The same three-term identity in every degree (Riemann's theta formula in general); other pairs of lattices in one genus from codes; degree 5 and beyond, where `J⁽ⁿ⁾` is no longer cuspidal.
- **Open.** `J⁽⁴⁾` vanishes exactly on the Jacobian locus (Schottky, Igusa): not attempted.

### 1.269 The trace over the odd part of the level when level and discriminant share the prime 2; Tunnell's classes `n ≡ 1, 2 (mod 8)` reduced to an identity of counts

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only), `TauTrack/GrossZagier/`:
  - `TunnellClassesLocal.lean`, `TunnellClassesOddCoeff.lean`: the local sums and the coefficients of `Θ_K` slashed by `Γ₀(32)` when `D = D₂·D_o` with `D₂ ∈ {−4, −8}` and `D_o` odd (`OddSplit`).
  - `TunnellClassesOddTrace.lean`: **`qExpansion_traceMF_odd_coeff`**: every coefficient of the trace from level `L·|D_o|` to level `L` of `Θ_K`-products, `L = e·|D₂|`, as `oddTraceRHS` (a class number term and genus sums twisted by `χ_{D₂}`). The corpus's earlier trace (`localTraceSum`) assumed level and discriminant coprime.
  - `TunnellClassesGenus.lean`: `qExpansion_traceOddS_coeff`, `qExpansion_traceOddU_coeff` (the two classes); `traceOddS_iff_genusCountS`, `traceOddU_iff_genusCountU`; witnesses `genusCountS_one`, `genusCountU_one`; **`tunnell_central_value_mod8_eq_1_of_genusCountS`**, **`tunnell_central_value_even_of_genusCountU`** and the vanishing criteria `L_twist_eq_zero_iff_of_genusCountS/U`.
  - Named inputs, one per class, replacing `TraceOddS/U` of 1.261: `GenusCountS n`, `GenusCountU m`: for `m < 9`, the Sturm polynomial in the embedding numbers by type at 2 equals `32·genusSum`. They name no modular form, no trace and no `L`-value. Checked in exact arithmetic for all squarefree `n ≡ 1 (mod 8)` and `m ≡ 1 (mod 4)` up to 520 (`scripts/numerics/tunnell_classes_interface.py`).
  - Account: `docs/TUNNELL-CLASSES-1-2.md` §5.4, §8.1–§8.3.
- **Statement.** For squarefree `n ≡ 1 (mod 8)`: `L(f₃₂ ⊗ χ_{−4n}, 1) = a(n)²·ϖ/(4√n)`, and for `n = 2m`, `m ≡ 1 (mod 4)`: `L(f₃₂ ⊗ χ_{−8m}, 1) = b(m)²·ϖ/(2√(2m))`, each from one identity between counts of embeddings of `ℤ[√−n]` into the orders `S`, `U` by type and class-number expressions. The trace side is complete; the boundary term is half of the coprime case, because in `Γ₀(32)` only upper-triangular classes modulo `D_o` carry a constant term.
- **Classical link.** Gross (1987), Proposition 6.4 (recalled) for prime level coprime to `D`; Tunnell (1983) by Waldspurger. The link made here: the product relation for the local sums at 2 comes from the CRT factorisation at the identity matrix, with no Gauss sum evaluated.
- **Could parallel.** Any level sharing a prime with the discriminant (level 64, the curves `y² = x³ − 4m²x`).
- **Open.** `GenusCountS n`, `GenusCountU m` for all `n`, `m`: the count of triples `(α, β, b)` through the bimodule decomposition for the orders `S`, `U` (the inert analogue is `GrossHeightTunnell*.lean`); the `m = 0` identity is Gauss's three-squares theorem (`S73.LegendreThreeSquares.gauss`), the link not yet written.

### 1.270 Theta series of degree `n` on `Γ₀⁽ⁿ⁾(N)`: Weil operators by intertwining, the character `χ_L(det D)`, Siegel modular forms with level, the Yoshida lifts at 11 and 37 as forms

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only; no named inputs; no kernel checks), `TauTrack/SiegelLevel/` (eight files):
  - `Tuples.lean`, `Weyl.lean`, `Covariance.lean`: Weyl operators `W(p, t)` on `ℂ[Aⁿ]`, `A = L^∨/L`, normalised with the phase `exp(−πi Σ⟪p_i, t_i⟫)`, so that the three generator operators intertwine them with no cocycle; **`exists_isWeilOperator`**: every `γ ∈ Sp(2n, ℤ)` has an invertible `R` with `R ∘ W(h) = W(γh) ∘ R` and `Θ_vec(γZ) = j(γ, Z)^k · R Θ_vec(Z)` (closure induction on `standardSubgroup_eq_top`).
  - `Gamma0.lean`: `Gamma0 n N` (`C ≡ 0 mod N`); `exists_eval_zero_of_mem_Gamma0` (for `γ` in it, evaluation at 0 after `R` is a multiple of evaluation at 0); `thetaMultiplier : Gamma0 n N →* ℂ`; **`siegelTheta_smul_of_mem_Gamma0`**.
  - `Generation.lean`: **`Gamma0_eq_genSubgroup`**: `Γ₀⁽ⁿ⁾(N)` is generated by `gT S`, `gU U`, `gL (N·S)` and the diagonal embeddings of `Γ₀(N)ⁿ`.
  - `Character.lean`: `siegelTheta_dPoint` (`Θ(diag τ) = ∏ ϑ(τ_i)`); **`siegelTheta_smul_eq_nebentypus`**: `Θ_L(γZ) = χ_L(det D)·det(CZ + D)^k·Θ_L(Z)` for every even lattice of rank `2k` and level dividing `N`, in every degree.
  - `Form.lean`: `SiegelLevelForm n k N χ` (holomorphic, `χ(det D)`-equivariant, bounded after every slash by `Sp(2n, ℤ)`), with addition, scalars, restriction of level; `slash_siegelTheta_eq` (every slash of `Θ_L` is a linear form in `Θ_vec`); `thetaLevelForm`.
  - `Yoshida.lean`: `quatThetaForm`; **`yoshidaCusp11Form`**, **`yoshidaCusp37bForm`**, **`yoshidaDiag37aForm`** as elements of `SiegelLevelForm n 2 N 1` in every degree, and `yoshidaCusp11_smul` etc. on `Γ₀⁽²⁾(11)`, `Γ₀⁽²⁾(37)`.
  - Script `scripts/numerics/siegel_level_gamma0.py`; account `docs/SIEGEL-LEVEL.md`.
- **Statement.** The lifts of 1.248 and 1.250, until now functions on `ℍ_n`, are Siegel modular forms of weight 2, level 11 and 37, trivial character. Cuspidality (Φ at every cusp) is not part of this entry.
- **Classical link.** Andrianov–Maloletkin (1975) for the transformation law of theta series of degree `n` with level; Yoshida (1980) for the lifts (both recalled). The links made here: on `Γ₀⁽ⁿ⁾(N)` the operators `W(Ap, Cp)` and `W(Ap, 0)` coincide exactly, so evaluation at 0 is an eigenvector by invariance under multiplication operators alone, with no Gauss sum of degree `n` and no Schur lemma; the character is found on generators, the only Gauss sum being the one in the degree-one Hecke–Schoeneberg law.
- **Could parallel.** Odd rank on `Γ₀⁽ⁿ⁾(4N)` (the intertwining relations do not use the rank); theta series with pluriharmonic coefficients; Hecke operators with level.
- **Open.** Φ at every cusp and cuspidality of the lifts; uniqueness of `R(γ)` (a homomorphism `Sp(2n, ℤ) → GL(ℂ[Aⁿ])`).

### 1.271 Kohnen–Zagier beyond dimension one: the averaged formula in every dimension; weight 24, both eigenforms, at `D = 1` and `D = 5`; the fourth Fourier coefficient of the adjoint lift

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only), `TauTrack/ShimuraKohnen/`:
  - `KohnenZagierAveraged.lean`: for `D > 0` fundamental and weight `4j` (`j ≥ 2`), the pairing form `peterssonInnerFd_shkCusp_poincarePos`, **`poincarePos_coeff_eq_sum_L`** (the `|D|`-th coefficient of the `D`-th Poincaré series of the plus space is an explicit constant times `Σ_f L(f ⊗ χ_D, 2j)/⟨f, f⟩` over the newforms of level one), and **`averaged_kohnenZagier_pos`** (`Σ_i |c_{g_i}(D)|²/⟨g_i, g_i⟩` equals the same sum for every orthogonal basis `(g_i)` of the plus space). `kohnenZagierPos_of_orthogonal_splitting`: the individual formula from an orthogonal splitting; the dimension-one theorem of the corpus is recovered from it.
  - `KohnenZagierAveragedNeg.lean`: `pjPlusK_coeff_eq_sum_L`, the same for `D < 0`, weight `4m − 2` (`m ≥ 5`), on the Jacobi side.
  - `AdjointFourierFour.lean`: **`adjointFourierFour`**: for a `T₂`-eigenform `f` of weight `4j` with eigenvalue `a`, the coefficient of `e(τ)` in `(Φ₁*f)` at frequency 4 is `(a − 2^{2j−1})·b(f)·e^{−2πv}`, by unfolding over the forms of discriminant 4; this replaces `T(4)` on the plus space, which the corpus does not have.
  - `KohnenZagierWeight24.lean`, `KohnenZagierWeight24Five.lean`: `dim S⁺_{25/2} = 2`, Kohnen's isomorphism by a `2 × 2` determinant, the Kohnen forms `kohnenForm f`; **`kohnenForm_orthogonal`**; **`kohnenZagier_weight24_at_one`**, **`kohnenZagier_weight24_five`** (the individual formula for both eigenforms of weight 24 at `D = 1` and `D = 5`, no hypotheses); `L_weight24_central_value_pos`; **`a2_sq`**: `a(2)² = 1080·a(2) + 20468736`, so `a(2) = 540 ± 12√144169`, read off the Shimura lift; `kohnenZagier_weight24_of_relation` for every fundamental `D > 0` from Kohnen's relation `c(4D) + χ_D(2)·2¹¹·c(D) = a(2)·c(D)` at `D`.
  - `PosPlusSpace.lean`: an appended section (multiplication by `E₆`, the two-coefficient criterion at `λ = 12`); nothing above it changed. `open private` is used in two new files to reach private lemmas of `AdjointPosAllD.lean` and `PosPlusSpace.lean`.
  - Script `scripts/numerics/kohnen_zagier_weight24.py`; account `docs/KOHNEN-ZAGIER-DIMENSION-TWO.md`.
- **Statement.** In the first level-one weight with two newforms, Waldspurger's formula holds individually for each, at `D = 1, 5`, with the orthogonality of the two half-integral weight forms proved from the frequency-4 coefficient of the adjoint and `a₁(2) ≠ a₂(2)`. The averaged formula holds in every dimension.
- **Classical link.** Kohnen–Zagier (1981), Kohnen (1980, 1985) (recalled). The link made here: orthogonality in the plus space from two reproducing identities (frequencies 1 and 4) of the adjoint lift, with no Hecke operator on half-integral weight and no self-adjointness argument; the quadratic equation for `a(2)` from the lift, not the trace formula.
- **Could parallel.** The frequency-`m²` coefficient of `Φ_D*` in general gives `T(m²)`-type relations in every dimension; weights 28, 32, 34, 38 (`D > 0`) by the same two-coefficient criterion.
- **Open.** Kohnen's relation at every fundamental `D` (then the weight-24 formula holds for all `D`); weight 30 and the Jacobi side need a module structure on `PlusCuspForm`.

### 1.272 Siegel's `Φ` at every cusp for theta series of prime level; the Yoshida lifts at 11 and 37 are non-zero cusp forms on `Γ₀⁽²⁾(11)`, `Γ₀⁽²⁾(37)`

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only; no named inputs), `TauTrack/SiegelLevel/`:
  - `Unique.lean`: `eq_smul_of_commute_weyl` (an operator commuting with all Weyl operators is a scalar); **`IsWeilOperator.unique`**.
  - `Boundary.lean`: `tendsto_siegelThetaVec_pinch_pad` (the vector-valued theta series in the pinch limit); `BoundaryOp`, the relation `KRel` between elements of `Sp(2(n+1), ℤ)` fixing the last basis vector and elements of `Sp(2n, ℤ)`, and `KRel.boundaryOp`.
  - `Klingen.lean`: **`exists_decomposition`**: for `N` prime, `Sp(2(n+1), ℤ) = Γ₀(N)·P ∪ Γ₀(N)·J·P`, `P` the stabiliser of the last basis vector. `Generation.lean` gains stabiliser subgroups and a Bézout vector lemma (statements of 1.270 unchanged).
  - `Cusp.lean`: `tendsto_slash_siegelTheta_pinch_of_kRel(_gJ)`; `BoundaryPair` (the boundary value of `F|γ` is `χ(γ₀)` or `χ(γ₀)·κ` times a slash of `G` one degree down); `BoundaryPair.tendsto_zero`; `boundaryPair_quatThetaForm` (`κ = −1/N`); `SiegelLevelForm.IsCuspForm` (`Φ(F|γ) = 0` for every `γ ∈ Sp(2n, ℤ)`); **`yoshidaCusp11Form_isCuspForm`**, **`yoshidaCusp11Form_ne_zero`**, **`yoshidaCusp37bForm_isCuspForm`**, **`yoshidaCusp37bForm_ne_zero`** (also for the index type `Fin 2`); **`yoshidaDiag37aForm_not_isCuspForm`** with its boundary values at every cusp: `cusp37a|q'` and `−(1/37)·cusp37a|(Jq')`; level 32: `yoshidaCusp32Form` as a form, `Φ = 0` on the two double cosets `Γ₀·P`, `Γ₀·J·P`.
  - `Fourier.lean`: `hasSum_yoshidaCusp11Form` etc.: the Fourier coefficients of the forms are the Gram counts `yoshidaCoeff11`, `yoshidaCoeff37b`, `yoshidaCoeff37a`, `yoshidaCoeff32` of 1.248 and 1.250.
  - Script `scripts/numerics/siegel_level_cusps.py`; account `docs/SIEGEL-LEVEL.md` §7–§12.
- **Statement.** At prime level the boundary value at any cusp of a combination of theta series of one level is the same combination one degree down, up to a constant depending only on the weight, `|L^∨/L|` and the multiplier. Hence the lifts at 11 and 37b, which vanish in degree 1, are cusp forms, and they are non-zero.
- **Classical link.** Yoshida (1980), Böcherer–Schulze-Pillot (1991) for the Yoshida lifts as cusp forms (recalled). The link made here: two double cosets for prime level and the uniqueness of the Weil operator reduce every cusp to the standard one and its Fricke image, with no classification of `0`-dimensional cusps.
- **Could parallel.** Composite level, where more orbits occur (four at `N = 4`).
- **Open.** Level 32 at the remaining cusps (`gcd(c, 32) ∉ {1, 32}`), where the boundary value involves individual components of the vector-valued theta series; Fourier expansion of a general `SiegelLevelForm`; `γ ↦ R(γ)` packaged as a homomorphism.

### 1.273 Heegner points at every prime level, through `(j(τ), j(Nτ))`: Shimura reciprocity for a class of functions on `X₀(N)`, the Hecke orbit as a Galois orbit, and the bridge structure

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only), `TauTrack/HeegnerBridge/`, `N` prime, `K` any imaginary quadratic field:
  - `Trace.lean`, `Rationality.lean`: `IsGamma0Fn N R F` (holomorphic on `ℍ`, `Γ₀(N)`-invariant, meromorphic at both cusps with `q`-expansions over `R`); **`exists_aeval_j_eq_trace`** (the trace to level one is a polynomial in `j` over `R`); **`exists_rational_expression`** (every such `F` is a rational expression in `j` and a separating function `s` of the class, with denominator a square Vandermonde); `isGamma0Fn_j`, `isGamma0Fn_jN`.
  - `CMValues.lean`: `RatExpr.psi_value`, **`RatExpr.artin_value`**: Shimura reciprocity for the whole class at CM points of the order of conductor `f`.
  - `Roots.lean`: **`natCard_ker_mapPic`**: `#ker(Pic(O_{fp}) → Pic(O_f)) = p − χ_K(p)` for every prime `p ∤ f`; **`nodup_roots_modularPolyAt_jPic`**: the roots of `Φ_p(j(c), ·)` are simple and are the neighbours of `c` and the classes above it.
  - `Heegner.lean`: `HeegnerPrime K N`, `IsHeegnerPoint` (`j(τ) = j(c)`, `j(Nτ) = j([𝔫]c)`); **`exists_heegnerTau`** for every class of every order of conductor prime to `N`; `injective_orbitVal_heegner`; `psi_heegnerValue`, `artin_heegnerValue`; **`hecke_orbit_isHeegnerPoint`**, **`sum_hecke_eq_sum_fibre`**: at an inert prime `q`, the Hecke orbit of a Heegner point is the Galois orbit `Pic(O_{fq}) → Pic(O_f)`; `cls_ne_cls'_mul`.
  - `Bridge.lean`, `Points.lean`: **`ModularBridge N W`** (coordinates `x`, `y` in the class over `ℚ` satisfying the Weierstrass equation of `W`); `equation_heegner`, `artin_smul_point` (S1 with the Galois action over `K[f]`, of the type of the field `y` of `RingClassHeegnerPoints`), **`sum_pointC_fibre`** (S2 in `W(ℂ)` from the Eichler–Shimura relation of the parametrisation), `isHeegnerPoint_fricke`.
  - Hypotheses of the theorems, each true and not containing the conclusion: a pair of ideals of norm `N`; `f ≠ 1` or `K ≠ ℚ(i), ℚ(√−3)`; non-degeneracy `[𝔫] ≠ [𝔫']` in `Pic(O_f)`; `q` inert; the Eichler–Shimura relation (only in `sum_pointC_fibre`).
  - Script `scripts/numerics/heegner_bridge_nondegenerate.py`; account `docs/HEEGNER-BRIDGE.md`.
- **Statement.** Heegner points of `X₀(N)`, their field of definition, the Galois action and the norm relation hold for every prime `N`, every `K` and every conductor prime to `N`, once the curve's parametrisation is given by coordinates in the class. No instance of `ModularBridge` exists yet, and `RingClassHeegnerPoints` itself is not yet constructed from it.
- **Classical link.** Gross, *Heegner points on X₀(N)* (1984); Shimura reciprocity (both recalled). The link made here: counting the roots of `Φ_p(j(c), ·)` (degree `p + 1` against `p − χ_K(p)` classes above plus the neighbours) replaces the lattice classification, the fibre uniqueness and the Hecke–Picard bijection of the level-11 system (`Heegner/Level11HeegnerSystem.lean` §3.2, §3.3, §4.1, about 2 160 lines at class number one) by about 850 lines valid for all prime `N` and all `K`.
- **Could parallel.** Composite `N` (the trace and the root count are prime-by-prime).
- **Open.** (S2) transported from `W(ℂ)` to `W(K[fq])`; (S5); non-degeneracy as a lemma for `f²|D| > 4N²` and the degenerate conductor one (class numbers one and two); (S4); (S3) the Frobenius congruence; instances at 17, 19, 37 (task T005 for the instance data). First non-degenerate fields: `ℚ(√−47)` for 17a1 and 37a1, `ℚ(√−31)` for 19a1.

### 1.274 Kohnen's `T(4)` on the plus space in the vector-valued model; `T₂ ∘ Φ_D = Φ_D ∘ T(4)`; Kohnen–Zagier at weight 24 for every fundamental `D > 0`

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only; no named inputs), `TauTrack/ShimuraKohnen/`:
  - `PlusHeckeFour.lean`: **`heckeFour`**: Kohnen's operator `T(4)` on `PosPlusCuspForm λ` for every even `λ`, defined by the coefficient formula `c(4N) + 2^{2λ−1}c(N/4)` (`N ≡ 0 mod 4`), `c(4N) + (−1)^{⌊N/4⌋}2^{λ−1}c(N)` (`N ≡ 1 mod 4`), and shown to preserve the space by the `S`-law of the two image components; `heckeFour_coeff_fundamental`.
  - `ShimuraHeckeFour.lean`: **`heckeT_two_shkLinPos`**: `T₂(Φ_D H) = Φ_D(T(4)H)` for every fundamental `D > 0` and even `λ ≥ 2`; `heckeFour_eq_smul_of_lift`; **`kohnen_relation_of_eigen`** (Kohnen's relation at every fundamental `D > 0` for every `T(4)`-eigenform).
  - `KohnenZagierWeight24All.lean`: `heckeFour_kohnenForm` (`T(4) g_f = a_f(2) g_f`, two derivations); `kohnen_relation`; **`kohnenZagier_weight24_fundamental`**: `|c_{g_f}(D)|²/⟨g_f, g_f⟩ = ((11)!/π¹²)·D^{23/2}·L(f ⊗ χ_D, 12)/⟨f, f⟩` for both eigenforms of weight 24 and every fundamental `D > 0`, no hypotheses; `L_weight24_twist_central_value_nonneg`, `…_eq_zero_iff` (`L(f ⊗ χ_D, 12) ≥ 0`, `= 0` iff `c_{g_f}(D) = 0`).
  - Script `scripts/numerics/plus_hecke_four.py` (also `T(4)` on the spaces of weight 29/2 and 33/2, as script results); account `docs/KOHNEN-ZAGIER-DIMENSION-TWO.md` §5, §9 (private lemmas reached by `open private`).
- **Statement.** Waldspurger's formula in Kohnen–Zagier's form holds individually for both newforms of weight 24 at every fundamental discriminant `D > 0`, and the twisted central values are non-negative.
- **Classical link.** Kohnen (1980) for `T(4)` and the plus space; Kohnen–Zagier (1981) (recalled). The link made here: in the vector-valued model `(h₀, h₁)` of the plus space, the plus condition is built into the two components, so `T(4)` preserving the space follows from six modular images at `−1/τ` and `i² = −1`, with no projection operator and no `Γ₀(4)`. Hecke equivariance of the lift, not orthogonality, is what makes each lift diagonal.
- **Could parallel.** Weights 28 and 32 (`λ = 14, 16`) given the two-coefficient criterion there; `T(p²)` for odd `p` by the same method; self-adjointness of `T(4)` (task T006).
- **Open.** Self-adjointness of `T(4)`; the generic dimension-two statement; odd `λ` (weights 30, 34, 38) on the Jacobi side.

### 1.275 The Heegner system over Kolyvagin conductors from a modular bridge: (S1), (S2), (S5) at every prime level

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only), `TauTrack/HeegnerBridge/{Transport, System}.lean`, `N` prime, any imaginary quadratic `K`:
  - **`mapPointToC_injective`**, `mapPointToC_point`: points over `K[f]` embed into `W(ℂ)`, and the Heegner point goes to the value of the parametrisation at the Heegner point of `ℍ`; **`sum_pow_smul_point`**: the norm relation (S2) along a generator of `Gal(K[fq]/K[f])`.
  - **`not_dvd_kolyvaginConductor`**: `N` never divides a Kolyvagin conductor (Kolyvagin primes are inert, `N` splits), with no assumption on the bad set; `cls_ne_cls'_of_one`.
  - `systemPoint`, **`trace_systemPoint`**: exactly the field `trace` of `RingClassHeegnerPoints`, from the Eichler–Shimura relation of the parametrisation at each Kolyvagin prime; **`exists_basePointCoeff_eq_incl_sum`**, `exists_yK`, `heegnerYK`: (S5) by Galois descent.
  - `ringClassHeegnerPointsOf` assembles `RingClassHeegnerPoints` but takes the fields `frob_cong`, `τ₀`, `τ₀_not_mem`, `σ'`, `t`, `isOfFinAddOrder_t`, `conj_y` as arguments: it is an interface for the remaining work and is not cited as a theorem.
- **Statement.** For any curve with a `ModularBridge`, a non-degenerate field and the Eichler–Shimura relation, the Heegner system satisfies (S1), (S2) and (S5) over all Kolyvagin conductors; (S3) and (S4) remain.
- **Classical link.** Gross, *Kolyvagin's work on modular elliptic curves* (1991) §3 (recalled).
- **Open.** (S4) by the dihedral route (`docs/HEEGNER-BRIDGE.md` §9); (S3) level-free (task T007); non-degeneracy for `f²|D| > 4N²`; conductor one for class numbers one and two; instances (task T005). (Update 15 Dec 2026: (S3) level-free and the instances at 17 and 19, 1.279; non-degeneracy for `f²|D| > 4N²`, 1.276; conductor one over class-number-one fields, 1.287.)

### 1.276 Complex conjugation on the Heegner system of a modular bridge (S4); non-degeneracy for `f²|D| > 4N²`

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only), `TauTrack/HeegnerBridge/{ConjJ, CMConj, SystemConj, NonDegenerate}.lean`:
  - **`IsGamma0Fn.apply_J_smul`**: `F(−τ̄) = conj F(τ)` for every function of the class over `ℚ` (rational expansions high in `ℍ`, then the identity theorem), so for `j`, `j(N·)` and the coordinates of every bridge; `jN_J_smul`.
  - **`conj_jPic_star`**, **`isHeegnerPoint_J_smul`**: `−τ̄` of a Heegner point for `𝔫` is a Heegner point for `𝔫'`, located by the dihedral relation `res_conjGal_ringClassFieldOf` alone (no root count, no non-degeneracy); `complexConj_not_mem_fixingSubgroup`.
  - `mapPointCoeffToC_conjPoint`, `ModularBridge.pointC_J_smul`; **`ModularBridge.FrickeRelation B ε`** (`P ∘ w_N = ε·P + T₀`, `T₀` a rational torsion point; for an optimal parametrisation `ε = −w_N`, `T₀ = φ(0)`, by Manin–Drinfeld); **`conj_systemPoint`**: the field `conj_y` for `systemPoint`.
  - `ringClassHeegnerPointsOfFricke`: `RingClassHeegnerPoints` for `systemPoint` from the bridge, the Heegner data, the Eichler–Shimura relation and the Fricke relation, with one argument taken from the structure's own fields: `hfrob` (= `frob_cong`, (S3), task T007).
  - **`abs_discr_le_four_mul_im_sq`**: `|D_K| ≤ 4 (Im ι y)²` for every non-rational integer `y` of an imaginary quadratic `K`; **`cls_ne_cls'_of_lt`**: `[𝔫] ≠ [𝔫']` in `Pic(O_f)` whenever `𝔫 ≠ 𝔫'` and `f²|D| > 4N²`.
- **Statement.** Of the five conditions of a Heegner system, (S1), (S2), (S4), (S5) hold at every prime level for every curve with a modular bridge and a Fricke relation, over every imaginary quadratic `K` with `[𝔫] ≠ [𝔫']` in `Cl(K)` (automatic for `|D| > 4N²`). (S3) is the one condition left.
- **Classical link.** Gross, *Kolyvagin's work on modular elliptic curves* (1991) Prop. 5.3 (recalled).
- **Open.** (S3) (T007); instances with their Fricke relation (T005); fields with `[𝔫] = [𝔫']` in `Cl(K)` (class numbers one and two, `|D| ≤ 4N²`). (Update 15 Dec 2026: (S3) and the instances, 1.279; the class-number-one fields, 1.287.)

### 1.277 Tunnell's classes 1 and 2: the Hurwitz-order count, the boundary proved, the interior reduced to gluing and genus arithmetic

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only; `decide +kernel` twice, light), `TauTrack/GrossZagier/TunnellClassesHurwitz*.lean` (thirteen files):
  - Stage I: `hurwitzCount_S`, `hurwitzCount_U`: the count of triples `(α, β, b)` in the Hurwitz order with `α, β` pure of norm `N` and `32 | nrd(αb − bβ)` equals `18·sturmS`, `18·sturmU`; `genusCountS_of_hurwitzCountS`, `genusCountU_of_hurwitzCountU`; the reduction `hurwitzCount_eq_sum_fineCount`, `hurwitzCount_zero_eq` (Gauss's three-squares theorem).
  - **`fineBoundary`**: the boundary count (`αb = bβ`) for every squarefree `N > 1`, `N ≡ 1, 2 mod 4`, no hypotheses; `tunnell_central_value_mod8_eq_1_of_fineInteriorS`, `tunnell_central_value_even_of_fineInteriorU`.
  - The interior: vectors of norm `N` as optimal embeddings of `𝓞_K`, `K = ℚ(√−N)` (`TunnellClassesHurwitzPic`); **`ncard_homSet`**: intertwiners of a pair of embeddings of norm `k` number `2·ν([𝔦], k)`; `card_fiber_classOf` (each class has twelve vectors); **`pairCount_eq_genus`**: the intertwiner pair count as a genus-character sum; `genusChar_W_odd`.
  - **`tunnell_central_value_mod8_eq_1_of_glue_arith`**, **`tunnell_central_value_even_of_glue_arith`**: Tunnell's formulas from two named inputs, both true (checked exactly by `scripts/numerics/tunnell_classes_hurwitz.py --pairs`) and neither containing the conclusion: `GlueCount` (the glued interior count is `2^{−|T'|}` times the intertwiner pair count) and `GenusArith` (finite genus-character and divisor-sum arithmetic).
- **Statement.** For squarefree `n ≡ 1 mod 8` and `n = 2m`, `m ≡ 1 mod 4`, Tunnell's central-value formulas reduce to an equidistribution statement for gluing at odd primes and a finite identity of genus characters.
- **Classical link.** Gross, *Heights and the special values of L-series* (1987) §1–3; Tunnell (1983) (recalled). The link made here: Tunnell's theta-series coefficients as counts of intertwining pairs in the Hurwitz order, so that Gross's optimal-embedding machinery (`S73`) computes them.
- **Open.** `GenusArith` (routine, needs `primeDiscrsOf(−4n) = insert (−4) (primeDiscrsOf n)`); `GlueCount` (the sign-reversing map `Φ_p` of `docs/TUNNELL-CLASSES-1-2.md` §11.3 step 4(ii)); then Tunnell unconditional for these classes. (Update 15 Dec 2026: both proved and the formulas unconditional, 1.283.)

### 1.278 Weak and strong BSD in formal-conjectures' formulation: the bridge to TauCeti, `Ш` as the same group over every number field, `StrongBSD` for 11a1

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only; task T003, implemented by Gemini, reviewed here), `TauTrack/BSDBridge/`:
  - `Statements.lean`: the definitions of `google-deepmind/formal-conjectures` at commit `1888ddd` (`HasMeromorphicContinuation`, the period, minimal discriminant, regulator, Tamagawa product, `tateShafarevich`, `WeakBSD`, `bsdQuotient`, `StrongBSD`), restated in namespace `FormalConjectures`; compared here definition by definition with the upstream files (differences are dot notation, the `⁄` notation for `baseChange`, and explicit universe annotations). Upstream's `sorry` instance `mordell_weil` is replaced by TauCeti's proved Mordell–Weil instance.
  - `LocalApprox.lean`, `ShaBridge.lean`: **`tateShafarevichEquivSha`**: formal-conjectures' `Ш` (continuous cohomology, local conditions at all places) is isomorphic to TauCeti's `E.sha`, for every elliptic curve over every number field (local injectivity of the coefficient map, Milne, *Arithmetic Duality Theorems* I.3.10, by explicit approximation at real places and all finite places, `p = 2` included).
  - `InvariantsBridge.lean`: `regulator_eq`, `period_eq_minimalRealPeriod`, `tamagawaProduct_eq` over `ℚ`.
  - `LSeriesBridge.lean`, `Main.lean`: `abscissaOfAbsConv_LFunction_le` (`≤ 3/2`); **`strongBSD_iff_birchSwinnertonDyer_and_finite_sha`**, `weakBSD_iff_analyticOrderAt_eq_finrank` over `ℚ` given a continuation to `ℂ`; `bsdQuotient_eq`; **`weakBSD_curve11a1`**, **`strongBSD_curve11a1`** (with 1.264–1.267).
  - `WeakBSDCurves.lean`, `AnalyticCurves.lean`: `WeakBSD` for 27a3, 32a2, 288a1, 37a1, 389a1; `tunnell_congruent_number_iff_of_weakBSD`.
- **Statement.** The strong form of the Birch–Swinnerton-Dyer conjecture, in the formulation of formal-conjectures, holds for 11a1; the weak form holds for 11a1, 27a3, 32a2, 37a1, 288a1 and 389a1.
- **Classical link.** Milne, *Arithmetic Duality Theorems* I.3.10 (recalled). The link made here: the two Lean definitions of `Ш` (Galois cohomology with continuous local conditions; TauCeti's) are the same group over every number field.
- **Open.** `StrongBSD` for the other curves (needs `Ш` finite and the leading coefficient at each); `WeakBSD` from TauCeti's rank clause for every curve with a continuation (general, given modularity). (Update 15 Dec 2026: `StrongBSD` for 11a3 (1.280), Cremona's 11a2 (1.284), 17a1 and 19a1 (1.288).)

### 1.279 The Frobenius congruence at every prime level, and the Heegner systems of 19a1 over ℚ(√−31) and 17a1 over ℚ(√−47)

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only; tasks T005 and T007, implemented by Gemini, reviewed here), `TauTrack/HeegnerBridge/Congruence/` and `TauTrack/HeegnerBridge/Instances/`:
  - `AwayInt.lean`, `BoundedDenom.lean`: coordinates of any `B : ModularBridge N W` have bounded denominators; `bridgeDenomInt B` and the localisation `ℤ[1/M]`.
  - `CyclotomicDescent.lean`, `HeckeKronecker.lean`: cyclotomic descent at every prime (2 included); Kronecker's congruence `Φ_ℓ(X, Y) ≡ (X^ℓ − Y)(X − Y^ℓ) mod ℓ` carried to `q`-expansions, `kroneckerQuot`; integrality of cleared Heegner values.
  - `LocalReduction.lean`, `FrobCong.lean`: **`frob_cong_systemPoint`**, the axiom (S3) of 1.275 at every prime level; **`ringClassHeegnerPointsOfBridge`**, the full Kolyvagin input `RingClassHeegnerPoints` from a modular bridge, a `FrickeRelation` and the Eichler–Shimura relation alone (with 1.273–1.276).
  - `GenusOneFricke.lean`, `GenusOneBridge.lean`: for a curve with the genus-one data of `BSDLadder/GenusOneHonda` (theta difference of two quaternary forms) and an integral isometry `Pᵀ G P = A` of their Gram matrices, the modular bridge with coordinates in `ℤ[1/2]`, the Fricke relation with `ε = −1`, and the Eichler–Shimura relation at every good prime (from the Honda traces).
  - `Bridge19.lean`, `Bridge17.lean`: `bridge19`, `fricke19` (`T₀ = (5, −10)`, order 3), `hecke19`; `bridge17`, `fricke17` (`T₀ = (7, −21)`, order 4), `hecke17`.
  - `QuadraticSplit.lean`: 19 splits in ℚ(√−31) and 17 in ℚ(√−47), with `[𝔫] ≠ [𝔫']` in `Pic`.
  - `HeegnerSystem19.lean`, `HeegnerSystem17.lean`: **`ringClassHeegnerPoints19`**, **`ringClassHeegnerPoints17`**, and `_of_field` versions over any Heegner field with `disc ≠ −3, −4` and non-degeneracy; excluded sets `{2, 19}` and `{2, 17}`.
  - Scripts `heegner_bridge_19_17.py` (equations to `q^35`, torsion orders, `P(w_N τ) = −P(τ) + T₀`) and `kronecker_heegner_cong.py` (`Φ_3, Φ_5, Φ_7` mod ℓ, descent at level 19, Heegner congruences) pass.
- **Statement.** For 19a1 and 17a1, the Heegner points on the ring class fields of ℚ(√−31) and ℚ(√−47) satisfy every axiom of a Kolyvagin system (norm relations, Frobenius congruence, Fricke action, Eichler–Shimura), with nothing assumed.
- **Classical link.** Kronecker's congruence for the modular polynomial and the Eichler–Shimura relation (recalled); Gross, *Kolyvagin's work on modular elliptic curves* §3 (recalled). The link made here: the Frobenius congruence is proved once for every prime level from a bridge whose coordinates have bounded denominators, so each new curve costs only its bridge, its Fricke relation and its traces; for the genus-one levels these come from a Gram isometry of two quaternary forms.
- **Open.** Kolyvagin's bound for 19a1 and 17a1 (large image, the unramified argument and `y_K ∉ pE(K)`, as in `Index11/ShaAllPrimes`), then `StrongBSD` through 1.278; bridges at levels where `X₀(N)` has genus above one. (Update 15 Dec 2026: the first two done over ℚ(√−2), 1.287, 1.288.)

### 1.280 Strong BSD for 11a3, and weak and strong BSD along isogenies over ℚ

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only; no named inputs; from the link-up scan `docs/LINKUPS-2026-12-14.md`), `TauTrack/Linkups/Isogeny11.lean`, `BSD11a3.lean`:
  - **`weakBSD_iff_of_isogeny`**: for an isogeny `E₁ → E₂` over ℚ, formal-conjectures' `WeakBSD` holds for `E₁` if and only if it holds for `E₂` (equal `L`-functions, equal ranks).
  - **`strongBSD_iff_of_isogeny`**: the same for `StrongBSD`, given that `L(E₂, s)` is entire and the two BSD quotients agree. The second input is Cassels' theorem, true and discharged below for 11a3.
  - `sha_eq_bot_of_card_selmerGroup_eq_index`: over a number field, `Ш(E₁) = 0` follows from `#Sel_φ(E₁) = [E₂(K) : φE₁(K)]` and `Ш(E₂) = 0`. With it, **`sha_curve11a3_eq_bot`**, `tateShafarevich_curve11a3_eq_bot` and `weakBSD_curve11a3`.
  - `tamagawaProduct_curve11a3 = 1`, `isGlobalMinimal_curve11a3`.
  - The real place: `range_pointMapHom_phi11Real_eq_top` (the 2-division polynomial of 11a1 has one real root, so the 5-isogeny is onto on real points), `natCard_ker_phi11Real = 5`, **`minimalRealPeriod_curve11a3`**: `Ω(11a3) = 5·Ω(11a1)`.
  - `bsdQuotient_curve11a3` (equal to that of 11a1), **`birchSwinnertonDyer_curve11a3`** (TauCeti's form), **`strongBSD_curve11a3`** (formal-conjectures' form).
  - Labels: the corpus and TauCeti use LMFDB labels, so `curve11a2` is Cremona's 11a1 and `curve11a3` is Cremona's 11a3, `y² + y = x³ − x²`, the curve `X₁(11)`.
- **Statement.** The Birch–Swinnerton-Dyer conjecture holds for 11a3 with no hypotheses, in both TauCeti's and formal-conjectures' strong form. Weak BSD is an isogeny invariant over ℚ. Strong BSD is one as well, given Cassels' equality of BSD quotients.
- **Classical link.** Cassels, *Arithmetic on curves of genus 1* VIII (1965); Tate (1966): isogeny invariance of BSD (recalled); Vélu (1971) for the isogeny. The link made here: with 1.278, each new strong BSD result transfers along its isogeny class once the periods and the Tamagawa numbers are compared, and the real period is compared through the kernel and image of the isogeny on real points.
- **Open.** Cremona's 11a2 (LMFDB 11.a1), which needs the other 5-isogeny; the isogeny classes of 19a1 and 17a1 once round 3 gives their strong BSD. (Update 15 Dec 2026: Cremona's 11a2 proved, 1.284.)

### 1.281 Gross's constant is a Petersson norm: Gross's formula at every discriminant, Böcherer's identity in period form, one shape at 11, 37 and 32

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only; no named inputs), `TauTrack/Linkups/GrossPeriods.lean`, `BochererPeriods.lean`, `CentralValues.lean`:
  - `L_eq_of_coe_eq`, `L_twistForm_chiD_eq`: the Birch–Manin twist and the twist of the Rankin–Selberg files have the same `L`-function.
  - **`two_pi_mul_peterssonInner_cusp37b`**: `2π⟨f_b, f_b⟩ = 3·L(f_b, 1)·Ω_b`; **`kappa_eq_peterssonInner`**: `κ = i·(4π²/3)·⟨f_b, f_b⟩`, the constant of 1.224.
  - **`gross_formula_37b_of_isFundamentalDiscr`**: the modular-symbol formula of 1.224, previously checked at the 23 discriminants of the table, at every fundamental `D < 0` inert at 37.
  - `sqrt_mul_L_twist_cusp37b`: `√|D|·L(f_b ⊗ χ_D, 1) = 2π·Ω_b·m(D)²`; `two_pi_mul_peterssonInner_eta11` and `sqrt_mul_L_twist_eta11`: `√|D|·L(f₁₁ ⊗ χ_D, 1) = π·Re w·m₁₁(D)²` for every fundamental `D < 0` inert at 11.
  - **`bocherer_yoshidaCusp11Form`**, **`bocherer_yoshidaCusp37bForm`**: each Yoshida lift (1.248, 1.272) is a non-zero Siegel cusp form of degree 2, and `√|D|·L(f ⊗ χ_D, 1)` is a period times the square of its Fourier coefficient at `T_D`.
  - `HasCentralValueFormula` and **`centralValueFormulas_three_levels`**: one predicate, with instances for 11a1, 37b1 and 32a2 (Tunnell's formula, 1.262).
- **Statement.** The definite form (1.244) and the modular-symbol form (1.224) of Gross's formula are one statement, valid at every admissible discriminant. At levels 11, 37 and 32 each twisted central value times `√|D|` is a period of the newform times the square of an integer: Gross's `m(D)`, a Fourier coefficient of the Yoshida lift, or Tunnell's `a(n)`.
- **Classical link.** Gross, *Heights and the special values of L-series* (1987) Prop. 11.2; Waldspurger (1981); Böcherer and Schulze-Pillot (1991); Tunnell (1983); the Riemann bilinear relation and Birch–Manin (recalled). The link made here: one comparison at `D = −8` (`m = 2`) identifies Gross's constant with the Petersson norm, which puts 1.224, 1.244, the Yoshida lifts and Tunnell's formula in one normalisation.
- **Open.** The comparison of `π·Re w` and `Ω_b` with TauCeti's minimal periods; Böcherer's identity at level 32.

### 1.282 Heegner systems of 19a1 and 17a1 over every Heegner field with `|D| > 4N²`

- **Status.** Proved in Lean (14 Dec 2026; standard axioms only), `TauTrack/Linkups/HeegnerLargeDiscr.lean`: `discr_ne_of_lt`, **`ringClassHeegnerPoints19_of_lt`**, **`ringClassHeegnerPoints17_of_lt`**.
- **Statement.** For every imaginary quadratic `K` in which `N = 19` (resp. 17) splits and `|disc K| > 4N²` (1444, resp. 1156), the Kolyvagin input `RingClassHeegnerPoints` exists. The non-degeneracy input of 1.279 and `D ≠ −3, −4` are discharged by `cls_ne_cls'_of_lt` (1.276).
- **Classical link.** Gross, *Kolyvagin's work on modular elliptic curves* (1991) §3 (recalled).
- **Open.** `y_K ∉ pE(K)` over such fields (class number at least 2); the class-number-one route is task T008. (Update 15 Dec 2026: T008 done, 1.287.)

### 1.283 Tunnell's classes 1 and 2 unconditional: gluing equidistribution and genus arithmetic proved

- **Status.** Proved in Lean (15 Dec 2026; standard axioms only; no named inputs; no kernel `decide`), `TauTrack/GrossZagier/TunnellClassesHurwitz{GenusArith, GlueLocal, GlueFlip, Glue}.lean`:
  - **`genusArith_of_split`**: the input `GenusArith` of 1.277 for every splitting `D = E·D_o` with `E` an even prime discriminant and `D_o` odd. The ingredients are complement symmetry from the product formula for genus characters, `r_{S, {E} ∪ T}(2^j n) = χ_S(2^j)·r̃_{S,T}(n)`, and the pairing of `S` with `S ∪ {P}` at `p ∤ n₁`. Instances `genusArith_S`, `genusArith_U`.
  - **`glueCount_general`**: for `2N = 2^e·D_o`, `D_o` odd and squarefree, `4^e ∣ N·k₊`, `4^e ∣ N·k₋` and `D_o ∣ k₊ + k₋`, `fineCount N k₊ k₋ · 2^{|T|} = intertwinerPairCount N k₊ k₋`, with `T` the primes of `D_o` not dividing `k₊`. The fine set is the set of glued intertwiner pairs (`ncard_fineSet`). Gluing is automatic at 2 (`hdvd_two_pow_of_nrd`) and at `p ∣ (D_o, k₊)` (`glue_dvd`, through isotropic vectors mod `p`); at `p ∤ k₊` exactly one sign glues (`glue_sign`). The signs are equidistributed by an involution `ι` on decorated quadruples, built from a generator `ḡ` of `𝒪α + 𝒪p` (the Hurwitz order has class number one): `exists_gen_Vp`, `iota_iota`, `ncard_sgn_flip`. `glueCount_of`, `glueCount_S`, `glueCount_U`.
  - **`tunnell_central_value_mod8_eq_1`**: `L(f₃₂ ⊗ χ_{−4n}, 1) = a(n)²·ϖ/(4√n)` for squarefree `n ≡ 1 (mod 8)`, `n > 1`; **`tunnell_central_value_even`**: `L(f₃₂ ⊗ χ_{−8m}, 1) = b(m)²·ϖ/(2√(2m))` for squarefree odd `m ≡ 1 (mod 4)`. Here `a`, `b` are the coefficients of `tunnellSeries 1`, `tunnellSeries 2` and `ϖ` is the lemniscate constant.
- **Statement.** With 1.262 (`n ≡ 3 (mod 8)`), Tunnell's central-value formula with its constant is proved for every squarefree `n` in the three classes where the root number of `E_n : y² = x³ − n²x` is `+1`: `n ≡ 1, 2, 3 (mod 8)`.
- **Classical link.** Tunnell, *A classical Diophantine problem and modular forms of weight 3/2* (1983), by Shimura's correspondence and Waldspurger; Gross, *Heights and the special values of L-series* (1987) §1–3 (recalled). The link made here: the proof runs through Gross's definite quaternion method in the Hurwitz order and Rankin–Selberg, with no forms of half-integral weight. Tunnell's coefficients become counts of glued intertwiner pairs, and equidistribution of the gluing at an odd prime comes from an explicit involution, without local matrix algebras.
- **Open.** The curve form `L(E_n, 1)` for these classes, as `L_congruentCurve_one` gives for `n ≡ 3 (mod 8)`; one statement for all squarefree `n` (the classes `n ≡ 5, 6, 7 (mod 8)` have root number `−1`); the relation with Tunnell's congruent-number criterion (1.250). (Update 15 Dec 2026: all three done, 1.285.)

### 1.284 BSD for Cremona's 11a2: the whole isogeny class of `X₀(11)`

- **Status.** Proved in Lean (15 Dec 2026; standard axioms only; no named inputs), `TauTrack/Linkups/Velu11a2.lean`, `Curve11a2.lean`, `Selmer11a2.lean`, `BSD11a2.lean`; account `docs/BSD-11A2.md`; exact checks `scripts/numerics/bsd_11a2.py`. Cremona's labels: `E₁ = 11a1 = X₀(11)` (TauCeti's `curve11a2`), `E₂ = 11a2 = y² + y = x³ − x² − 7820x − 263580` (TauCeti's `curve11a1`, LMFDB 11.a1), `E₃ = 11a3 = X₁(11)`.
  - **`phi11a2`**: Vélu's 5-isogeny `φ : E₁ → E₂` with kernel `E₁(ℚ) = ⟨(5, 5)⟩`, `degree_phi11a2`, and **`pullbackDifferential_phi11a2`**: `φ^*ω₂ = ω₁`. The rational maps (denominator `(x − 5)(x − 16)`) are checked against the Vélu sums and the equation of `E₂`.
  - `Curve11a2`: `torsion_cremona11a2_eq_bot` (Nagell–Lutz, with root exclusions mod 11 and mod 3), `finrank_point_cremona11a2 = 0` (pulled along `φ`), `tamagawaProduct_cremona11a2 = 1` (`I₁` at 11), `isGlobalMinimal_cremona11a2`, `weakBSD_cremona11a2`.
  - The real place: `φ` is onto on real points (`range_pointMapHom_phi11a2Real_eq_top`; the real root of the 2-division polynomial of `E₂` is bounded to twelve decimals), the real kernel has order 5, `realKummerRatio_phi11a2 = 1/5`, **`minimalRealPeriod_cremona11a2`**: `Ω(11a2) = Ω(11a1)/5`.
  - The descent: for the dual `ψ = φ̂ : E₂ → E₁`, `ker ψ ≅ μ₅` Galois-equivariantly (`weilDualEquiv`); `μ₅(ℚ₅) = 1` (`rootsOfUnity_five_placeFive`, since `(2ζ + 2ζ⁴ + 1)² = 5` has odd valuation); `ψ^*ω₁ = 5ω₂`, so Cassels' local formula gives `#H¹_ψ(ℚ₅) = 5`; `5^i·11^j` is a fifth power in `ℚ₅` only for `i = j = 0`, so restriction to `ℚ₅` embeds `Sel_ψ`; **`natCard_selmerGroup_dual_phi11a2`**: `#Sel_ψ = 5 = [E₁(ℚ) : ψE₂(ℚ)]`; **`sha_cremona11a2_eq_bot`** from `Ш(11a1) = 0` by 1.280's `sha_eq_bot_of_card_selmerGroup_eq_index`.
  - **`bsdQuotient_cremona11a2`** (equal to that of 11a1, `Ω(11a1)/5`), **`birchSwinnertonDyer_cremona11a2`** (TauCeti's form), **`strongBSD_cremona11a2`** (formal-conjectures' form), and **`strongBSD_isogenyClass_X₀_11`**, `birchSwinnertonDyer_isogenyClass_X₀_11`: the three curves 11a1, 11a2, 11a3 together.
- **Statement.** The Birch–Swinnerton-Dyer conjecture, in TauCeti's form and in the strong form of formal-conjectures, holds with no hypotheses for every elliptic curve over ℚ isogenous to `X₀(11)`. For 11a2 every invariant is computed: trivial torsion, rank 0, Tamagawa product 1, `Ω = Ω(X₀(11))/5`, `Ш = 0`.
- **Classical link.** Vélu (1971) for `φ`, the quotient of `J₀(11)` by its cuspidal group (Ogg 1974, Mazur 1977); Cassels, *Arithmetic on curves of genus 1* VIII (1965): the local Kummer-ratio formula, used here at `ℝ` and at 5; the isogeny invariance of the BSD quotient (Cassels 1965; Tate 1966), here obtained for this pair from the explicit local data. The link made here: the `ψ`-descent needs only the prime 5, because `μ₅(ℚ₅) = 1` makes the local condition at 5 alone cut the Selmer group down to the image of `E₁(ℚ)`.
- **Could parallel.** The isogeny classes with a `μ_p`-kernel dual: 19a, 17a and 37b through 1.280's `strongBSD_iff_of_isogeny`; the generic form of `μ_p(ℚ_p) = 1` and the `p`-th power test in `ℚ_p`.
- **Open.** `Sel_ψ ≅ E₁(ℚ)` as groups (only the orders are compared); moving the Weil-dual and kernel lemmas into S56's generic section.

### 1.285 Tunnell's theorem for every squarefree `n`: `L(E_n, 1) = c(n)²·ϖ/(κ(n)√n)`, and the root number `−1` of the classes 5, 6, 7 by Birch's twisting lemma at level `N`

- **Status.** Proved in Lean (15 Dec 2026; standard axioms only; no named inputs on the formulas), `TauTrack/CentralValue32/CongruentCurveTwo.lean`, `CongruentCurveLFunction.lean`, `TwistFrickeLevel.lean`, `Eta32Fricke.lean`, `TunnellAllN.lean`; account `docs/TUNNELL-ALL-N.md`, outline in `docs/PROOF-OUTLINES.md`; script `scripts/numerics/tunnell_all_n.py`.
  - **`L_congruentCurve_one_eq_tunnellCoeff`**: for every squarefree `n ≥ 1` and every continuation `F` of the `L`-series of `E_n : y² = x³ − n²x` to a set containing 1, `F 1 = c(n)²·ϖ/(κ(n)√n)`, where `c(n) = a(n) = (tunnellSeries 1).coeff n`, `κ = 4` for odd `n`, and `c(n) = b(n/2) = (tunnellSeries 2).coeff (n/2)`, `κ = 2` for even `n` (`tunnellCoeff`, `tunnellKappa`). `L(E_n, s)` is entire for every squarefree `n` (`exists_isContinuationOn_univ_congruentCurve_of_squarefree`).
  - The curve form in the classes 1 and 2: `L_congruentCurve_one_mod8_eq_1`, `L_congruentCurve_two_mul_one`, from 1.283 through `congruentCurve_LFunction_eq_of_twist`: `a_k(E_n) = c(k)·a_k(E₁)` for every completely multiplicative `c` that agrees with `(−n/·)` at the primes `p ≡ 1 (mod 4)` and vanishes at the odd primes dividing `n` (since `a_p(E₁) = 0` for `p ≡ 3 (mod 4)`, the twist by `χ_{−n}`, `χ_n` or `χ_{−4n}` gives the same curve); at 2, `y² = x³ − 4m²x` is minimal (`isMinimal_congruentCurveInt_two_mul`, Tate's algorithm read modulo 8).
  - **`FrickeLevel.normalizedFricke_twistForm`** (Birch's twisting lemma at level `N`, weight 2): if `f|W_N = c₀·f` and `ψ` is a primitive quadratic character of conductor `r` prime to `N`, then `f ⊗ ψ` is an eigenform of `W_{Nr²}` with eigenvalue `c₀ψ(−N)/N`; **`FrickeLevel.L_twistForm_one_eq_zero`**: the central value vanishes when the sign is `−1`.
  - The classes 5 and 7: `f₃₂|W₃₂ = −f₃₂` (`eta32Form_frickeGL_smul`) and `χ_D(−32) = −1` for `D = n`, resp. `D = −n`. The class 6: `g = f₃₂ ⊗ χ₈`, built as a translate of `f₃₂` by `1/8`, lies on `Γ₀(64)` with `g|W₆₄ = −g` (`gForm`, `gForm_frickeGL_smul`, `qExpansion_gForm_coeff`), and `E_{2m} = g ⊗ χ_{−m}` with `χ_{−m}(−64) = −1`. Hence **`L_congruentCurve_one_eq_zero_of_mod8`**: `L(E_n, 1) = 0` for squarefree `n ≡ 5, 6, 7 (mod 8)`; on the coefficient side `c(n) = 0` there (`x² + 2y²` misses 5 and 7 mod 8, `x² + 4y²` misses 3 mod 4).
  - **`L_congruentCurve_one_eq_zero_iff_tunnellCoeff`** (unconditional), **`tunnell_congruent_number_iff_of_rankClause_all`**: under the rank clause of BSD for `E_n`, `n` is congruent iff `c(n) = 0`; `isCongruentNumber_of_rankClause_of_mod8`; the ternary forms `tunnell_congruent_number_iff_ternary_odd`, `_even`.
  - Values: `L(E₁, 1) = ϖ/4`, `L(E₂, 1) = ϖ/(2√2)`, `L(E₁₀, 1) = 2ϖ/√10`, `L(E₁₇, 1) = 4ϖ/√17`, `L(E₄₁, 1) = 0`, `L(E₅, 1) = L(E₆, 1) = L(E₇, 1) = 0`.
- **Statement.** Tunnell's central-value formula with its constant holds for every squarefree `n`, with no hypotheses: `L(E_n, 1) = c(n)²·ϖ/(4√n)` for odd `n` and `c(n)²·ϖ/(2√n)` for even `n`. In particular `L(E_n, 1) = 0` if and only if Tunnell's ternary counts satisfy his equality, and, under the rank part of BSD, Tunnell's criterion decides every congruent number.
- **Classical link.** Tunnell, *A classical Diophantine problem and modular forms of weight 3/2* (1983), both formulas with his constant `β = ϖ`; Birch's twisting lemma and the pseudo-eigenvalue of a twist, `w(f ⊗ ψ) = w(f)ψ(−N)` (Atkin–Li 1978); Tate's algorithm at 2; the root number `−1` of `E_n` for `n ≡ 5, 6, 7 (mod 8)`. The links made here: with 1.262 and 1.283, the whole of Tunnell's formula is reached by Gross's quaternion method and Rankin–Selberg, without half-integral weight; and the class 6 is brought to a level prime to the twisting character by moving to level 64 with `f₃₂ ⊗ χ₈`, which is a translate of `f₃₂` because its coefficients live on `n ≡ 1 (mod 4)`.
- **Could parallel.** `L_twistForm_one_eq_zero` for every newform of known Fricke sign (the eta-quotient forms at 11, 37, 389 and their twists); the translate construction of `f ⊗ χ₈` for the other CM forms whose coefficients are supported on `n ≡ 1 (mod 4)`.
- **Open.** The unconditional half `c(n) ≠ 0 → n` not congruent (Coates–Wiles for the CM curve `E_n`; construction sheet in `docs/TUNNELL-ALL-N.md` §10, with routes by elliptic units, Rubin's Euler system, Kolyvagin through S79, or a uniform 2-descent for primes `p ≡ 3 (mod 8)`); the sign `+1` in the classes 1, 2, 3 as a functional-equation statement; the twist at its exact Atkin–Li level rather than `Nr²`; rewiring `TunnellCongruentNumber.congruentCurve_LFunction_eq` through the general twist lemma. (Update 15 Dec 2026: the uniform 2-descent is done for Genocchi's four families, with `c(n) ≠ 0` and weak BSD on three of them, 1.295.)

### 1.286 Rank 0, `Ш` at the small primes and `L(E, 1)/Ω` for 19a1 and 17a1, with the prime-level invariants in general form

- **Status.** Proved in Lean (15 Dec 2026; standard axioms only; task T009, implemented by Gemini, reviewed here), `TauTrack/GenusOneBSD/`:
  - `Cubic76.lean`, `Selmer19a3.lean`, `Velu19.lean`: a 2-descent on 19a3 (`y² + y = x³ + x² + x`) over the cubic field of discriminant `−76` (class number one; the unit `1 + 2θ` excluded at 2), `#Sel₂(19a3) = 1`; Vélu's 3-isogeny `phi19 : 19a3 → 19a1` with kernel `{O, (0, 0), (0, −1)}`; **`finrank_point_E19Q`** (rank 0) and `sha_torsionBy_two_E19Q`.
  - `Selmer17a1.lean`: a 2-descent over `ℚ × ℚ(i)` on the model `Y² = X³ + 30X² + 289X`; the local conditions at 17 and 2 leave `#Sel₂ = 2 = #E(ℚ)[2]`; **`finrank_point_E17Q`** and `sha_torsionBy_two_E17Q`. `WeakBSD.lean`: **`weakBSD_curve19a1`**, **`weakBSD_curve17a1`**.
  - `ShaThree19Local.lean`, `ShaThree19Kummer.lean`, `ShaThree19Selmer.lean`, `ShaThree19.lean`: **`sha_torsionBy_three_E19Q`**, by the descent along `phi19` and its dual: Kummer ratios 3 at 19 and 1 at 3, `3` not a cube modulo 19 (`3⁶ ≡ 7`), and the Greenberg–Wiles formula give `#Sel₃(19a1) ≤ 3 = #E(ℚ)[3]`.
  - `PrimeLevelInvariants.lean`, general for `W/ℤ` with `Δ = −N^k`, `N` prime: **`galRep_surjective_of_prime_power_disc`** (`ρ̄_p` onto `GL₂(𝔽_p)` for odd `p ∤ k` with `a₂ ≢ 3 (mod p)`); **`localCondition_of_split_Ik`** (Kolyvagin's local input (h3) over a quadratic field in which `N` splits, for `p ∤ k(N − 1)`, `p ≠ N`) and `localCondition_ne_N_of_prime_power_disc`; **`descentClassesVanishAt_of_splitNode`** (the local vanishing at `w ∣ N` behind `Ш[N] = 0`, from an integral split-node witness `(x₀, y₀, α)` when `2k < min(12, N)`); `tamagawaProduct_of_split_Ik`. Instances: `card_torsion_E19Q = 3`, `card_torsion_E17Q = 4`, `tamagawaProduct_E19Q = 3`, `tamagawaProduct_E17Q = 4`, and the split nodes `(5, 9, 4)` at 19, `(7, 13, 12)` at 17, `(5, 5, 5)` at 11.
  - `CentralValuePeriod.lean`: **`exists_mul_L_one_eq_mul_minimalRealPeriod`**: for a genus-one curve with the data of 1.260 and 1.279 and Fricke sign `−1`, `m·L(f, 1) = k·Ω` with `k` prime to `m = ord(T₀)`, `T₀ = φ(0)`; the proof evaluates the parametrisation at the Fricke fixed point `i/√N`, with no Manin lattice. **`L_cusp_one_eq_minimalRealPeriod_div_of_lt`**: a crude bound fixes `k = 1`. `continuation_E19Q_one_eq_period_div_three` (`L(E, 1) = Ω/3`), `continuation_E17Q_one_eq_period_div_four` (`Ω/4`); `birchSwinnertonDyer_iff_of_rank_zero` (general), `bsdQuotient_E19Q`, `bsdQuotient_E17Q`.
  - Script `bsd_quotient_19_17.py` passes: `Ω(19a1) = 1.35975973348831…`, `Ω(17a1) = 1.54707975355112…`, `L/Ω = 1/3`, `1/4`.
- **Statement.** 19a1 and 17a1 have rank 0 and satisfy the weak BSD conjecture; `Ш[2] = 0` for both and `Ш[3] = 0` for 19a1; `L(E, 1) = Ω/3` and `Ω/4`; their BSD quotients are `Ω·#Ш/3` and `Ω·#Ш/4`.
- **Classical link.** Mazur, *Modular curves and the Eisenstein ideal* (1977): for prime `N` the cuspidal class `(0) − (∞)` has order `n = num((N − 1)/12)` and is all of `J₀(N)(ℚ)_tors` (Ogg's conjecture), and the component group at `N` is cyclic of order `n` (with Rapoport); the Eisenstein congruence `a_ℓ ≡ 1 + ℓ (mod n)`. For `N = 11, 17, 19`, where `J₀(N)` is the curve, `v_N(Δ) = c_N = #E(ℚ)_tors = n = 5, 4, 3`, and with the Hasse bound at 2 the congruence forces `3 − a₂ = n`. Serre (1972) for large image of semistable curves (a transvection from the Tate curve at `N`); Cassels' Kummer ratios; the Greenberg–Wiles formula. The links made here: `L(E, 1)/Ω = 1/n` read from the order of `φ(0)` and the value of the parametrisation at the Fricke fixed point, once for the genus-one prime levels; the local inputs of Kolyvagin's argument and `Ш[N] = 0` stated once for `Δ = −N^k`.
- **Could parallel.** A general `p`-isogeny descent (a Vélu isogeny `φ : E′ → E` of prime degree `p` with `c_N(E) = p`, `c_N(E′) = 1`, `c_p = 1`, `E′[φ] ≅ ℤ/p`, `p` not a `p`-th power modulo `N`; T009 report); the 2-descents at other prime levels.
- **Open.** The two descents as general theorems. (Update 15 Dec 2026: both general, 1.293.)

### 1.287 Class-number-one Heegner systems at every prime level; 19a1 and 17a1 over ℚ(√−2) with explicit `y_K`

- **Status.** Proved in Lean (15 Dec 2026; standard axioms only; task T008, implemented by Gemini, reviewed here), `TauTrack/HeegnerBridge/BaseOne/` and `TauTrack/HeegnerBridge/Instances/`:
  - `HeckeOrbitOne.lean`, `FrobCongOne.lean`, `SystemOne.lean`: **`HeegnerBaseOne`**: for a prime `N`, a `ModularBridge N W` with a `FrickeRelation`, and an imaginary quadratic `K` of class number one in which `N` splits, the base point is data. The conductor-one Hecke orbit (`hecke_orbit_isHeegnerPoint_one`), automatic non-degeneracy for non-empty conductors, the Frobenius congruence (S3) including the degenerate conductor `{q}` (`frob_cong_singleton_of_away`), and **`ringClassHeegnerPointsOfBase`**, `ringClassHeegnerPointsOfBaseAway`: the full `RingClassHeegnerPoints` system from that data (the shared structures of 1.273–1.279 unchanged).
  - `QuadTwist.lean`: `quadTwist W D` for every `W/ℤ` (`a₁ ≠ 0` allowed) with its anti-equivariant isomorphism over `K`; `y_K ∉ pE(K)` reduced to the minus part on the twist.
  - `SplitNeg2.lean`, `BaseOneModularCert.lean`, `HeegnerBase19.lean`, `HeegnerBase17.lean`: Sturm identities on `Γ₀(19)` and `Γ₀(17)` certified by Kronecker substitution, the evaluation of `E₄`, `E₆` at `i√2` through `SL₂(ℤ)`, and Bézout elimination: **`yK19 = (−1 − √−2, −3 − 2√−2)`** at `τ = (−6 + √−2)/19`, **`yK17 = (−√−2, −1 − 2√−2)`** at `τ = (−7 + √−2)/17`; `ringClassHeegnerPoints19Base`, `ringClassHeegnerPoints17Base`.
  - `Saturation19.lean`, `Saturation17.lean`: the minus parts on the twists by `−8`, `2·(9, 19)` on `Y² = X³ − 2X² − 36X + 118` and `(−3, 85)` on `Y² = X³ − 44X + 7120`; height bounds and a sieve over integral points; **`yK19_not_mem_nsmul`** (every odd prime, 3 included), **`yK17_not_mem_prime_nsmul`** (every prime, 2 included).
  - Script `heegner_base_19_17.py` passes (identities exact; `mpmath` agreement to 30 digits printed, not asserted). The Heegner points, the twists and the minus parts agree with an independent PARI calculation made here before the task.
- **Statement.** For 19a1 and 17a1 the Heegner point over ℚ(√−2) is explicit, the Kolyvagin system over the ring class fields of ℚ(√−2) holds with nothing assumed, and `y_K` is divisible in `E(K)` by no odd prime (by no prime at all for 17a1).
- **Classical link.** Birch, *Heegner points of elliptic curves* (1975), and Gross, *Kolyvagin's work on modular elliptic curves* (1991), recalled. The links made here: the class-number-one system is built once for every prime level with the base point as data; the explicit `y_K`, reached by certified modular identities with no numerical input, makes its non-divisibility a finite check, so Kolyvagin's argument runs without the Gross–Zagier formula, as for 11a1 (1.264–1.267).
- **Could parallel.** `heegnerBaseOne11` from the CM evaluations of `Level11.lean`, `Level11Neg8.lean` (T008 step 5, not attempted); the other class-number-one fields.
- **Open.** As under Could parallel.

### 1.288 Strong BSD at the genus-one prime levels: `X₀(11)`, `X₀(17)` and `X₀(19)` from one theorem

- **Status.** Proved in Lean (15 Dec 2026; standard axioms only; the joint target of round 3, implemented by Gemini, reviewed here), `TauTrack/BSDBridge/StrongBSDCurves.lean`:
  - **`strongBSD_of_prime_level_heegner`**: let `W/ℤ` have `Δ = −N^m` with `N > 4` prime, `0 < m`, `2m < min(12, N)`, `c₄` prime to `Δ`, an integral split-node witness at `N`, `c_N = ∏ c_v = #E(ℚ)_tors = m`, `#E_ns(𝔽_N) = N − 1`, and for every prime `p ∤ 2m`: `a₂ ≢ 3 (mod p)` and `p ∤ N − 1`. Given an entire `L(E, s)` with `L(E, 1) = Ω/m`, `Ш[p] = 0` for `p ∣ 2m`, and a Heegner system over a quadratic field in which `N` splits with `y_K ∉ pE(K)` for `p ∤ 2m`: rank 0, `Ш = 0`, TauCeti's `BirchSwinnertonDyer`, and formal-conjectures' `StrongBSD`. Kolyvagin at `p = N`, through the split node, supplies the rank as well.
  - `kolyvagin_19a1` (`p ∉ {2, 3, 19}`), `kolyvagin_19a1_at_19`, `kolyvagin_17a1` (`p ∉ {2, 17}`), `kolyvagin_17a1_at_17`.
  - **`sha_E19Q_eq_bot`**, **`sha_E17Q_eq_bot`**, `tateShafarevich_curve19a1_eq_bot`, `tateShafarevich_curve17a1_eq_bot`, **`birchSwinnertonDyer_E19Q`**, **`birchSwinnertonDyer_E17Q`**, **`strongBSD_curve19a1`**, **`strongBSD_curve17a1`**, `strongBSD_curve11a1_of_prime_level` (a second proof of 1.278's), **`strongBSD_genusOne_prime_levels`**.
  - Review: build under a 10 GB cap (30808 jobs, peak 5.8 GB); 28 declarations on the standard axioms; `Level19.curve19a1 = ⟨0, 1, 1, −9, −15⟩` and `Level17.curve17a1 = ⟨1, −1, 1, −1, −14⟩` by `rfl`; no existing Lean file changed.
- **Statement.** The Birch–Swinnerton-Dyer conjecture holds, with no hypotheses and in the strong form of formal-conjectures, for the three curves `X₀(11)`, `X₀(17)`, `X₀(19)`: the prime levels at which `X₀(N)` has genus one. Each has rank 0 and `Ш = 0`, and `L(E, 1)/Ω = 1/n`, where `n = num((N − 1)/12) = 5, 4, 3` is also the torsion order and the Tamagawa number at `N`.
- **Classical link.** Kolyvagin (1988–1990) with an explicit Heegner point; Mazur (1977) for `n` (1.286); for these three curves the full BSD formula was known (Kolyvagin's bound with descents at the small primes; Cremona's tables). The link made here: one theorem whose hypotheses are finite data at `N`, a Heegner system and descents at the primes dividing `2n`; the three instances differ only in that data.
- **Could parallel.** The isogeny classes 19a (19a2, 19a3) and 17a (17a2–17a4) through 1.280's `strongBSD_iff_of_isogeny` and the Selmer criterion used for 11a2 (1.284); `phi19 : 19a3 → 19a1` is already in Lean. Curves of prime conductor that are not `X₀(N)` itself need a bridge from an `X₀(N)` of higher genus (37b1 through its 3-isogeny, the scan's proposal T-C).
- **Open.** The isogeny classes of 19a1 and 17a1; the general `p`-isogeny descent of 1.286. The conditions `p ∤ N − 1`, `N` split in `K`, `2m < min(12, N)` and `Δ < 0` are removed in 1.289. (Update 15 Dec 2026: both done, 1.293.)

### 1.289 Kolyvagin's local condition through the Tamagawa number; strong BSD at prime level without `p ∤ N − 1`

- **Status.** Proved in Lean (15 Dec 2026; standard axioms only; task S4 of `docs/SCALING-UP.md`), `TauTrack/LocalTamagawa/` and `TauTrack/BSDBridge/StrongBSDTamagawa.lean`:
  - `SplitIndex.lean`: at split multiplicative reduction the index of the nonsingular reduction over an unramified extension is `v(Δ_min)` (`index_nonsingularReduction_baseChange_eq_of_isUnramified`), hence **`isCoboundary₁_of_unramified_of_splitMultiplicative`**: an unramified cocycle with `p·c` a coboundary is a coboundary when `p ∤ v(Δ_min)`. Nothing relates `p` to the residue characteristic.
  - `DescentVanishing.lean`: **`descentClassesVanishAt_of_splitMultiplicative`**, `tamagawaNumberAt_eq_localMinimalDiscriminantValuation` (`c_w = v_w(Δ_min)`), **`descentClassesVanishAt_of_splitMultiplicative_of_tamagawa`** (`p ∤ c_w`), `descentClassesVanishAt_of_localTorsion`, `descentClassesVanishAt_of_good_or_torsion_or_vanishing`.
  - `PrimePower.lean`, for `W/ℤ` with `|Δ| = N^k`: split multiplicative reduction at every `w ∣ N` from `c₄` prime to `Δ` and an integral node with a tangent slope in `𝔽_N`; `v_w(Δ_min) = k·v_w(N)` with `v_w(N) ∈ {1, 2}`; **`descentClassesVanishAt_forall_of_prime_power_disc`**, the local condition at every finite place of an imaginary quadratic field for every odd prime `p ∤ k`, `p = N` included and with no splitting condition on `N`; `rhoBarSurjective_of_natAbs_disc` (large image for either sign of `Δ`).
  - `Kolyvagin.lean`: **`kolyvagin_selmer_eq_span_of_vanishing`**, `kolyvagin_rank_and_sha_over_K_of_vanishing`, **`kolyvagin_over_rat_of_sign_neg_one_of_vanishing`**, `kolyvagin_over_rat_of_sign_one_of_vanishing`, with `DescentClassesVanishAt` at every place in place of (h3) and the condition above `p`; `GoodOrVanishingAt` and the four `_of_good_or_vanishing` forms.
  - `StrongBSDTamagawa.lean`: `kolyvagin_of_prime_power_disc`; **`strongBSD_of_prime_level_heegner_tamagawa`**, which is 1.288's theorem without `p ∤ N − 1`, without `N` split in `K`, without `2m < min(12, N)`, `#E_ns(𝔽_N) = N − 1`, `c_N = m` and `N ∤ 2α + a₁`, and with `|Δ| = N^m` in place of `Δ = −N^m`; `strongBSD_curve11a1_of_tamagawa`, `strongBSD_curve17a1_of_tamagawa`, `strongBSD_curve19a1_of_tamagawa`, `strongBSD_genusOne_prime_levels_of_tamagawa` through it.
  - Review: build under a 10 GB cap (30818 jobs; the agent's builds peaked at 5.8 GB under 7 GB); 15 headlines on the standard axioms; no existing Lean file changed. The Selmer step reaches five private declarations of `Kolyvagin/Main.lean` by `open private` and repeats its proof with the local step replaced.
- **Statement.** At a place of split multiplicative reduction the descent classes of Kolyvagin's argument vanish locally as soon as `p` does not divide the Tamagawa number `c_w = v_w(Δ_min)`, in every residue characteristic. For a curve over `ℤ` with `|Δ| = N^m` and split reduction at `N`, this holds at every place of every imaginary quadratic field for every odd `p ∤ m`. Strong BSD at prime level then needs the finite data at `N`, the central value, descents at the primes dividing `2m`, and a Heegner system.
- **Classical link.** Kolyvagin (1990) and Gross, *Kolyvagin's work on modular elliptic curves* (1991), recalled: the condition `p ∤ c_ℓ` at the bad primes. Tate's curve gives the component group `ℤ/v(Δ)` at split reduction (TauCeti's `index_nonsingularReduction_eq_localMinimalDiscriminantValuation`). The link made here: the corpus's unramified-cohomology route at the split node (1.266, 1.286) meets the Tamagawa number exactly. It replaces `E(K_w)[p] = 0`, which needed `p ∤ N − 1`, and the bound `max(4, v(Δ))` on the index.
- **Could parallel.** Non-split multiplicative places through the unramified quadratic extension (`c_w ∈ {1, 2}`); additive places with `c_w ≤ 4`. The six rank-0 curves of prime level 37–113 in `docs/SCALING-UP.md` §2 all have split reduction at `N` and `c₄` prime to `Δ`. Their integral nodes and tangent slopes, found by the agent and checked again by script here, are 37b1 `(8, 18)`, slopes 5 and 32; 67a1 `(54, 33)`, 30 and 37; 73a1 `(19, 27)`, 7 and 65; 89b1 `(21, 34)`, 20 and 68; 109a1 `(61, 24)`, 13 and 95; 113a1 `(29, 98)`, 31 and 81.
- **Open.** For those six curves: a bridge beyond genus one, `L(E, 1)/Ω`, the Heegner points, and `Ш[p]` at `p ∣ 2m` (S1, S2, S3 of `docs/SCALING-UP.md`). Making `kolyvagin_selmer_eq_span_of_local` in `Main.lean` a corollary of `kolyvagin_selmer_eq_span_of_vanishing`, which removes the repeated proof and the `open private`. Non-split and additive places. (Update 15 Dec 2026: for 37b1 the bridge and `L(E, 1)/Ω`, 1.292; its Heegner points are task T011.)

### 1.290 `L(E, 1)/Ω` from a period bridge at any level: the genus-one argument without genus one

- **Status.** Proved in Lean (15 Dec 2026; standard axioms only; task S2 of `docs/SCALING-UP.md`), `TauTrack/PeriodBridge/`:
  - `EichlerFricke.lean`: **`eichler_smul`** (`𝓔_f(γτ) = 𝓔_f(τ) + 2πi·period f γ` for `γ ∈ Γ₀(N)`); `FrickeEigen`, `frickeEigen_neg_one_of_slash`; **`exists_eichler_fricke_sub_eq`** and its converse; **`L_one_eq_two_mul_eichler`** (`L(f, 1) = 2𝓔_f(i/√N)` for sign `−1`); `eichler_fricke_add_eq_L_one`; `L_one_eq_re`.
  - `Basic.lean`: **`PeriodBridge N W`**, with fields `f`, `coeff_eq`, `param = exp_W ∘ 𝓔_f` and `Γ₀(N)`-invariance of `param`; no genus hypothesis and no coordinates on `ℍ`, so poles of `x, y` inside `ℍ` are allowed. Also `omegaLattice_le` (`2πi·Λ_f ⊆ Λ_W`); `ofLattice` (a bridge from that inclusion alone); `ofModularBridge` and `FrickeRelation.ofModularBridge` (the shared structures unchanged); **`FrickeRelation.frickeEigen`** (the Fricke sign of `f` follows from the relation on `W`, by discreteness of `Λ_W`); **`FrickeRelation.expCurve_L_one`** (`exp_W(L(f, 1)) = T₀`); `ofFrickeEigen`.
  - `CentralValue.lean`, for a Fricke relation of sign `−1` with `m = ord T₀`: **`FrickeRelation.exists_int_mul_L_one_eq`** (`m·L(f, 1) = kω` with `k` prime to `m`, for the least positive real period `ω`); **`exists_mul_L_one_eq_mul_minimalRealPeriod`** (`Δ < 0`); **`exists_int_two_mul_mul_L_one_eq_mul_minimalRealPeriod`** (`Δ > 0`: `2m·L = kΩ`); **`L_one_eq_minimalRealPeriod_div_of_lt`**; **`mul_L_one_eq_of_bounds`** and **`two_mul_mul_L_one_eq_of_bounds`** (two-sided bounds fix any `k₀`, not only `k = 1`); `exists_isContinuationOn_univ`, `FrickeRelation.continuation_one_eq_of_lt`, `FrickeRelation.birchSwinnertonDyer_iff_of_rank_zero`.
  - `GenusOne.lean`: `ofGenusOne`, `FrickeRelation.ofGenusOne`, `bridge19`, `fricke19`, `bridge17`, `fricke17`; 1.286's two theorems re-derived from the general ones; **`continuation_E19Q_one_eq_period_div_three'`**, **`continuation_E17Q_one_eq_period_div_four'`** from the same finite inputs.
  - `Manin.lean`, with no bridge: `L_one_eq_cuspIntegral`; **`manin_L_one_mem_omegaLattice`** (`(1 + p − a_p)·L(f, 1) ∈ 2πi·Λ_f` for `p ∤ N`); **`exists_rat_L_one_eq_mul_of_isRealPeriod`** (`L(f, 1)/Ω_f ∈ ℚ` with denominator dividing `1 + p − a_p`). Through a bridge: `exists_isRealPeriod_omegaLattice` (`Ω_f = d·ω` with `d ≥ 1`), `isRealPeriod_omegaLattice_of_mem` (`d = 1` when `ω ∈ 2πi·Λ_f`), **`exists_eq_mul_minimalRealPeriod_of_isRealPeriod`** and `exists_two_mul_eq_mul_minimalRealPeriod_of_isRealPeriod` (`Ω = ω` for `Δ < 0`, `Ω = 2ω` for `Δ > 0`), **`FrickeRelation.addOrderOf_dvd_of_hecke`** (`ord T₀ ∣ 1 + p − a_p`).
  - Review: build under a 10 GB cap (peak 5.9 GB; the agent's under 7 GB, peak 5.7 GB); the 152 declarations of `PeriodBridge/` and of 1.289's files all on the standard axioms (checked by a script over the modules' constants); no existing Lean file changed. PARI check of the 37b1 numbers below: `3L(E, 1) = 2ω` to 40 digits, `(8, 18)` of order 3.
- **Statement.** Let the weight-2 newform `f` of level `N` have the coefficients of `L(W, s)`, let `exp_W ∘ 𝓔_f` be `Γ₀(N)`-invariant, and let `φ(w_N τ) = −φ(τ) + T₀` with `T₀ ∈ W(ℚ)` of order `m`. Then `m·L(W, 1) = kω` with `k` prime to `m`. For a global minimal model, `m·L(W, 1) = kΩ` (`Δ < 0`) or `2m·L(W, 1) = kΩ` (`Δ > 0`), and numerical bounds fix `k`. Without any bridge, `L(f, 1)/Ω_f` is rational with denominator dividing `1 + p − a_p`; through a bridge, `Ω_f = d·ω` and `ord(T₀) ∣ 1 + p − a_p`.
- **Classical link.** Birch and Swinnerton-Dyer, *Notes on elliptic curves II* (1965), and Mazur–Swinnerton-Dyer (1974): `L(E, 1)/Ω` through the image of the cusp 0; Manin (1972) and Drinfeld (1973): rationality and cuspidal torsion (recalled). The links made here: 1.286's argument at the Fricke fixed point `i/√N` needs only the Eichler integral, the inclusion `2πi·Λ_f ⊆ Λ_W` and `T₀`; the Fricke sign of `f` follows from the relation on `W`; at genus one the general theorem returns `Ω/3` and `Ω/4` from the same finite inputs.
- **Could parallel.** 37b1 (`[0, 1, 1, −23, −50]`, `Δ = 37³`): `cusp37b`, `modularity_37b1`, `slash_fricke_cusp37b`, `L_cusp37b_one_re_pos` and `rel37b` are in Lean, and `3L(E, 1) = 2ω`, so `k = 2` in the `ω` form and `L/Ω = 1/3`. The bridge `X₀(37) → 37b1` has degree 2 and is unramified at `∞`, so the fibre over `O` contains a non-cuspidal point and no `ModularBridge` exists there. `PeriodBridge.ofLattice` needs only `2πi·Λ_f ⊆ Λ_W`: from `x = G/F` on `{F ≠ 0, f ≠ 0}`, `rel37b`, and the uniqueness argument of `pointC_eq_expCurve`. `T₀ = exp_W(L)` then follows from Manin at `p = 2` (`1 + 2 − a₂ = 3`) and `E(ℝ)[3] = {O, ±(8, 18)}`. The same pattern serves 389a1 and the other `X0…Curve.lean` levels.
- **Open.** `PeriodBridge 37 E37bQ` (S1 at 37); a Heegner system from a `PeriodBridge` (the Heegner construction 1.273–1.279 still reads the coordinates of a `ModularBridge`); the Manin constant `d = 1` for any curve; `Ω_f` when `L(f, 1) = 0`. (Update 15 Dec 2026: `PeriodBridge 37 E37bQ`, 1.292; the Heegner system from a bridge with a denominator is task T011.) (Update 15 Dec 2026: done in 1.297, T011: strong BSD for 37b1 with no hypotheses.)

### 1.291 Eisenstein side and cusp side: `η` and the modular parametrisation as exponentials of Eichler integrals, meeting at the cusp `0`

- **Status.** An organising link (15 Dec 2026, from the owner's question on `η` at the boundary and `ζ` in the interior); its pieces are in Lean in different places, and the joining theorem, Ogg's order of the cuspidal class, is not:
  - Eisenstein side: `Δ = η²⁴` (Mathlib's `ModularForm.discriminant`) and `Δ = (E₄³ − E₆²)/1728`; `etaQuotient_ne_zero` (TauCeti: no zeros in `ℍ`); the graded monoid of eta quotients (`docs/ETA-MONOID.md`); Kronecker's first limit formula (TauCeti `tendsto_epsteinZeta_sub`; DICTIONARY §7). TauCeti's Tate curve over `ℤ⟦q⟧` with `c₄ = E₄`, `c₆ = −E₆` as `q`-series and `Δ` of order exactly 1 (`TateCurve/Basic.lean`, `order_tateCurve_Δ`).
  - Cusp side: `PeriodBridge`, `φ = exp_W ∘ 𝓔_f` (1.290); `FrickeRelation.addOrderOf_dvd_of_hecke`, `ord T₀ ∣ 1 + p − a_p` (1.290); `c_w = v_w(Δ_min)` at split reduction (1.289).
- **Statement.** Two exponentials of Eichler integrals. On the Eisenstein side, `d log η = (πi/12)·E₂ dτ`, and `E₂ = 1 − 24Σσ₁(n)qⁿ` has constant term fixed by `ζ(−1) = −1/12` (`−24 = 2/ζ(−1)`); exponentiating lands in the multiplicative group, and eta quotients are modular units, with no zeros or poles in `ℍ` and divisors at the cusps. On the cusp side, `φ = exp_W ∘ 𝓔_f` lands in the elliptic curve. They meet in three places:
  1. **The cusp `0`.** `Δ(Nτ)/Δ(τ)` has divisor `(N − 1)((∞) − (0))` on `X₀(N)`, and its roots among eta quotients make `n·((0) − (∞))` principal with `n = num((N − 1)/12)` (Ogg). So `T₀ = φ(0)` has order dividing `n`, the input of `L(E, 1)/Ω = k/ord T₀` at the Fricke fixed point (1.286, 1.290). The `12` is `ζ(−1)`. The congruence `a_p ≡ 1 + p (mod ord T₀)`, `f` congruent to the Eisenstein series, is Mazur's Eisenstein ideal, the pattern `3 − a₂ = n` of round 3, and `addOrderOf_dvd_of_hecke`.
  2. **The finite place `N`.** Near the cusp the curve is Tate's `𝔾_m/q^ℤ`, whose discriminant is the `q`-series `q∏(1 − qⁿ)²⁴`, the expansion of `η²⁴`. At split reduction `v_N(Δ_min) = v_N(q) = c_N`, so 1.289's Tamagawa number is the order of vanishing of that series at the `N`-adic cusp.
  3. **The interior.** At a CM point `τ_K` the Eisenstein series is the Epstein zeta of the lattice, which for class number one is a multiple of `ζ_K = ζ·L(χ_D)`, with `log|η(τ_K)|` as Kronecker's constant (Chowla–Selberg). The Heegner points of the same `K` sit at those points, and `L(E/K, s) = L(E, s)L(E^D, s)` is the Rankin–Selberg product of `f` with the weight-one theta series of `K`, whose Dirichlet series is `ζ_K`. Rankin's method against `|f|²` gives `⟨f, f⟩` and the modular degree (1.156, 1.173, `docs/CS-FOUR-CURVES-BSD.md` item 2).
- **Classical link.** Dedekind, Kronecker (limit formula), Ogg (1974, the cuspidal class), Mazur (1977, the Eisenstein ideal), Tate (the curve `𝔾_m/q^ℤ`), Gross–Zagier (1986), Rankin (1939), all recalled. The link made here: one picture in which the corpus's `T₀`, Tamagawa number and Heegner field are the meeting points of `η` (and `ζ`) with the parametrisation.
- **Could parallel.** Higher genus: at 67, 89, 109, 113, Ogg's `n` is `11, 22, 9, 28`, while `ord T₀` on the rank-0 quotient is `1, 2, 1, 2`. The rest of the cuspidal group lies in the other factors of `J₀(N)`, which is the content of `ord T₀ ∣ 1 + p − a_p`.
- **Open.** Ogg's theorem in Lean (the order of `(0) − (∞)` from eta quotients, through the graded monoid); `Δ = q∏(1 − qⁿ)²⁴` for TauCeti's Tate curve linked to Mathlib's `η²⁴`; the CM-point evaluation of the Eisenstein series as `ζ_K` at the Heegner fields `ℚ(√−2)`, `ℚ(√−7)`.

### 1.292 The period bridge `X₀(37) → 37b1` beyond genus one: `L(37b1, 1) = Ω/3`, `T₀ = (8, 18)`, and strong BSD from `Ш[2]`, `Ш[3]` and a Heegner system

- **Status.** Proved in Lean (15 Dec 2026; standard axioms only; task S1 of `docs/SCALING-UP.md` at level 37), `TauTrack/Bridge37b/`:
  - `Connected.lean`: `isPreconnected_upper_setOf_ne_zero` (the upper half-plane minus the zeros of a nonzero analytic function is connected), `eventually_ne_zero_atImInfty`.
  - `Lattice.lean`: **`period_mem_periodLattice37b`** (`2πi·period f_b γ ∈ Λ_{37b1}` for `γ ∈ Γ₀(37)`), by an elliptic logarithm of `(G/F + 1/3, 2h/(F²f_b))` on `{F·f_b·h ≠ 0}` through `CurveLift.exists_lift` (1.173).
  - `Bridge.lean`: **`bridge37b : PeriodBridge 37 E37bQ`** (by `PeriodBridge.ofLattice`, 1.290), `three_mul_L_one_mem` (Manin at `p = 2`, `1 + 2 − a₂ = 3`), **`fricke37b : bridge37b.FrickeRelation (−1)`**.
  - `LBounds.lean`, `PeriodBounds.lean`: `1/2 < L(f_b, 1) < 41/50` (a 39-term tail bound by `decide +kernel` in exact rationals), `5/6 ≤ ω ≤ 3/2`.
  - `CentralValue.lean`: `isGlobalMinimal_E37bQ`, `minimalRealPeriod_E37bQ_eq` (`Ω = 2ω`, `Δ = 37³ > 0`), **`addOrderOf_T₀37b`** (= 3), **`L_cusp37b_one_eq_period_div_three`**, **`continuation_E37bQ_one_eq_period_div_three`**, `exists_isContinuationOn_univ_E37bQ'`. The bounds fix `k = 2` in `3L = kω`.
  - `FrickeSign.lean`: **`re_derivWeierstrassP_neg`** (`℘′ < 0` on `(0, ω/2)` for a lattice with real invariants whose real points are `ℤω`), **`T₀37b_eq_P8`** (`T₀ = (8, 18)`, not `(8, −19)`).
  - `StrongBSD.lean`: `tamagawaProduct_E37bQ = 3` (`I₃` at 37, node `(8, 18)`, slope 5), `card_torsion_E37bQ = 3`, **`strongBSD_curve37b1_of_heegner`**: from `Ш[2] = Ш[3] = 0` and a Heegner system with `y_K ∉ pE(K)` for `p ∤ 6`, rank 0, `Ш = 0`, `BirchSwinnertonDyer` and `StrongBSD` for 37b1, through 1.289's theorem.
  - Review: merged clean; build under a 10 GB cap (peak 5.9 GB; the agent's under 7 GB); `Lattice.lean` elaborated directly; the 287 declarations of `Bridge37b/`, `PeriodBridge/` and 1.289's files on the standard axioms (scan over the modules' constants); no existing Lean file changed.
- **Statement.** The degree-2 map `X₀(37) → 37b1`, `τ ↦ exp_W(2πi∫f_b)`, is `Γ₀(37)`-invariant and satisfies `φ(w₃₇τ) = −φ(τ) + (8, 18)`, and `L(37b1, 1) = Ω/3`. Its coordinates have poles in `ℍ`, which the `PeriodBridge` of 1.290 allows. Strong BSD for 37b1 follows from `Ш[2] = Ш[3] = 0` and a Heegner system. This is the first curve beyond genus one in the chain.
- **Classical link.** Mazur–Swinnerton-Dyer (1974): the two elliptic quotients of `X₀(37)`, the hyperelliptic involution and the rational points of `X₀(37)`; Manin (1972); Cremona's tables for `L/Ω = 1/3`, `c₃₇ = 3`, `#E(ℚ) = 3` (recalled). The link made here: the genus-one argument (1.286, 1.290) carried to level 37 through `PeriodBridge`, with `T₀` from Manin at `p = 2` and its sign from `℘′` on the real line.
- **Could parallel.** 67a1, 73a1, 89b1, 109a1, 113a1 (`docs/SCALING-UP.md` §2), through a relation of the same kind and the same period bounds; `re_derivWeierstrassP_neg` fixes the sign of `T₀` wherever `L(E, 1)` is a known fraction of `ω`.
- **Open.** The Heegner side. The pole `P` of `x` is the rational non-cuspidal point of `X₀(37)` with `j(P) = −7·137³·2083³` and `j(37P) = −7·11³` (the agent's numerics, 260 terms), not a CM value; `P = ι(0)` for the hyperelliptic involution `ι`, and the fibre of `φ` over `O` is `{∞, P}`, so no `ModularBridge` exists for 37b1. Over `ℚ(√−7)`, `τ_K = (−17 + √−7)/74` and `y_K = ((−27 − √−7)/8, (−31 + 3√−7)/16)`: on the curve, of infinite order, `y_K + ȳ_K = (8, 18) = T₀`, `rank E^{(−7)} = 1` (agent's numerics; checked again in PARI, `scripts/heegner_37b1_check.py`). The design of a bridge with denominator (`x = A/(j − j₀)²`, `y = C/(j − j₀)³`, `A, C` holomorphic on `ℍ`) and its cost are in `docs/SCALING-UP.md` S1. Also open: `Ш[2]`, `Ш[3]` for 37b1 (T010's descents), and the lattice equality `2πi·Λ_f = Λ_W`. (Update 15 Dec 2026: task T011, with `Ш[3]` through the descent of 1.293 along `37b3 → 37b1`.) (Update 15 Dec 2026: done in 1.297, T011: strong BSD for 37b1 with no hypotheses.)

### 1.293 BSD along isogenies of prime degree over `ℚ`: rank-0 transfer, 2-isogeny descent, odd prime-degree descent; strong BSD for the ten curves of conductor 11, 17 and 19

- **Status.** Proved in Lean (Gemini, task T010; merged 15 Dec 2026; standard axioms only), `TauTrack/IsogenyBSD/`, 7 modules, 7,658 lines:
  - `Transfer.lean`: **`birchSwinnertonDyer_iff_of_isogeny_of_rank_zero`**, **`strongBSD_iff_of_isogeny_of_rank_zero`** (inputs: global minimality, rank 0 on one side, `Ш = 0` on both, `φ^*ω₂ = c·ω₁`, and the finite identity `|c|·r_ℝ(φ)·c(E₂)·#E₁(ℚ)_tors² = c(E₁)·#E₂(ℚ)_tors²`); the one-step forms `strongBSD_of_isogeny_of_selmer_le`, `strongBSD_target_of_isogeny_of_dual_selmer_le`, which take a sharp Selmer bound in place of `Ш = 0` on the new side; `tamagawaNumberAt_of_split_Ik_abs` (`Δ = ±N^k`, extending `PrimeLevelInvariants.tamagawaNumberAt_of_split_Ik`); `isGlobalMinimal_of_coprime_c4_Δ` (a wrapper of TauCeti's `isGlobalMinimal_baseChange_of_isCoprime`).
  - `TwoIsogenyDescent.lean`: for `y² = x(x² + ax + b)`, **`mem_selmerGroup_twoIsogeny_iff`** (a class `d` lies in the Selmer group iff `N² = dM⁴ + aM²e² + (b/d)e⁴` is soluble in every `ℚ_v`), `dvd_b_of_mem_selmerGroup_twoIsogeny`, **`card_selmerGroup_twoIsogeny_le`**, transport along changes of variables, and local obstructions at `ℝ` and `ℚ₂`.
  - `OddPrimeIsogenyDescent.lean`: for a degree-`p` isogeny `φ : E₁ → E₂` at prime level `N` with a rational kernel point, `p ∣ N − 1`, `p` not a `p`-th power modulo `N`, `|Δ_i| = N^{k_i}`, `k_i < 12`, `φ^*ω₂ = ω₁`: **`selmerGroup_dual_eq_bot_and_card_selmerGroup_le_of_odd_prime_isogeny`** (`c_N(E₁) = 1`, `c_N(E₂) = p` ⇒ `Sel_φ̂ = 0`, `#Sel_φ ≤ p`) and **`card_selmerGroup_dual_le_of_odd_prime_isogeny`** (`c_N(E₁) = p`, `c_N(E₂) = 1`, and `Sel_φ = 0`, which `selmerGroup_eq_bot_of_sha_eq_bot_of_card_point_eq_one` gives from `Ш(E₁) = 0` and `#E₂(ℚ) = 1`, ⇒ `#Sel_φ̂ ≤ p`). The proof uses the orthogonality bound at `S = {p, N}` with two independent cyclotomic characters, `μ_p(ℚ_p) = 1` and `H¹(G_ℝ, ker φ) = 0`; it does not need `N` to be a non-`p`-th power in `ℚ_p`, which fails at 19 for `p = 3`.
  - `Curve19a3.lean`, `Class17a.lean`, `Class19a.lean`, `Conductor11_17_19.lean`: **`strongBSD_curve17a2`**, **`strongBSD_curve17a3`**, **`strongBSD_curve17a4`**, **`strongBSD_curve19a2`**, **`strongBSD_curve19a3`**, `strongBSD_isogenyClass_X₀_17`, `strongBSD_isogenyClass_X₀_19`, **`strongBSD_conductor_11_17_19`**, and 11a2 and 11a3 again through the general theorems (`strongBSD_cremona11a2_via_general`, `strongBSD_curve11a3_via_general`). TauCeti names the level-11 curves in LMFDB order: its `curve11a2` is `X₀(11)` (Cremona 11a1) and its `curve11a1` is Cremona 11a2.
  - Review: merged clean (b535593); build under a 10 GB cap (30,850 jobs, peak 6.9 GB); `TwoIsogenyDescent.lean` and `OddPrimeIsogenyDescent.lean` elaborated directly (16 s and 28 s, peak 6.3 and 6.9 GB); all 340 declarations of the folder on the standard axioms (scan over the modules' constants); no `sorry`, `axiom`, `native_decide` or `decide +kernel`; no existing file changed; `scripts/numerics/isogeny_classes_17_19.py` passes. Independently in PARI: the ten models are minimal, of conductor 11, 17 or 19, rank 0, with the stated torsion and Tamagawa numbers, and they match the three isogeny classes curve for curve (3, 4 and 3 curves, by `j`).
- **Statement.** Rank-0 BSD and strong BSD move along any isogeny over `ℚ` once one finite identity holds. The Selmer groups of a 2-isogeny are cut out by local solubility of quartics, and an odd prime-degree isogeny at prime level has Selmer groups bounded by `p` under the Tamagawa conditions above. Strong BSD holds for all ten curves of conductor 11, 17 and 19 in Cremona's tables. The Lean statement is a conjunction of the ten and does not claim that the list is complete.
- **Classical link.** Cassels (1965): isogeny invariance of the BSD quotient; the 2-isogeny descent (Birch–Swinnerton-Dyer 1963; Silverman X.4, recalled); Selmer groups of isogenies through Poitou–Tate orthogonality (the bound proved in TauCeti); Cremona's tables for the curves. The links made here: the three descents as general theorems over `ℚ`, with `p`-isogeny Selmer bounds read off `c_N` and the residue of `p` modulo `N`, the Eisenstein data of 1.286.
- **Could parallel.** Every rank-0 isogeny class at prime level whose edges have degree 2 or an odd prime with these data. At 37: `37b3 = [0, 1, 1, −3, 1]` (`Δ = 37`, `c₃₇ = 1`, torsion `⟨(1, 0)⟩`) maps to 37b1 (`c₃₇ = 3`) by a 3-isogeny; `3 ∣ 36` and `3¹² ≡ 10 (mod 37)`, so the first theorem gives `Sel_3(37b1) ≤ 3` and `Ш(37b1)[3] = 0` (T011, stage 5).
- **Open.** A 2-descent without a rational 2-torsion point, over the cubic field (37b1, 19a1-style; 1.286 has one instance); composite level; the image equality through the Cassels–Tate pairing (`docs/SCALING-UP.md` S3).

### 1.294 The twists by `−8` of 17a1 and 19a1: rank one, `Ш[p]`, `M19(ℚ) = ℤ·(9, 19)`, and `L(M, 1) = 0` by the twisting lemma

- **Status.** Proved in Lean (15 Dec 2026; standard axioms only; agent of the deep run, reviewed here), `TauTrack/TwistFamily/`, 7 modules, 1,356 lines; account `docs/TWIST-FAMILY.md`; script `scripts/numerics/twist_family_check.py` (56 exact checks). The models are `M17 = [0, 0, 0, −44, 7120]` (conductor `1088 = 2⁶·17`) and `M19 = [0, −2, 0, −36, 118]` (conductor `1216 = 2⁶·19`) of `Instances/Saturation17/19.lean`.
  - `Descent.lean` (general): **`finrank_eq_one_and_sha_eq_bot_of_twist`**: for `K` imaginary quadratic, `E, E'` over `ℚ` isomorphic over `K`, an odd prime `p`, `rank E(K) = 1`, `E(K)[p] = 0` and `Ш(E/K)[p] = 0`, a point of infinite order on `E'(ℚ)` gives `rank E'(ℚ) = 1` and `Ш(E'/ℚ)[p] = 0`. The step is `card_selmerGroup_le_card_selmerGroup_baseChange` (`#Sel_p(E'/ℚ) ≤ #Sel_p(E'/K)` for odd `p`, restriction being injective and Selmer to Selmer). Also `zmultiples_eq_top_of_forall_prime_nsmul_ne`.
  - `Twist17.lean`, `Twist19.lean`: Kolyvagin over `ℚ(√−2)` with the systems of 1.287 gives **`finrank_point_twist17_eq_one`**, **`sha_twist17_eq_bot`** (every odd `p`), **`finrank_point_twist19_eq_one`**, **`sha_twist19_eq_bot`** (every `p ≥ 5`; at 3 the image is not surjective, 19a1 having a rational point of order 3), **`zmultiples_G19_eq_top`** (`M19(ℚ) = ℤ·(9, 19)`, from `nsmul_ne_G19` and `2·S ≠ G19` by reduction mod 3), `finiteIndex_zmultiples_Pm17`; the same for `quadTwist curve17a1 (−2)`, `quadTwist curve19a1 (−2)`.
  - `TwistSum.lean`: **`quadTwist_baseChange_eq_quadraticTwistOf`** (the corpus's `quadTwist` is Tau Ceti's `quadraticTwistOf`, with no change of variables); `finrank_K_E17Q_eq_add`, `finrank_K_E19Q_eq_add` (`rank E(K) = rank E(ℚ) + rank M(ℚ)`), hence the rank of the twist a second way and, conversely, `rank E(ℚ) = 0` from the twist descent.
  - `TwistLFunction.lean` (general, any half-difference newform of prime level `N` from `GenusOneHonda`): `LFunction_eq_chi8_mul_of_traces` (`aₙ(M) = χ₋₈(n)aₙ(E)` from the traces at odd primes and the vanishing of the coefficients at powers of 2); `halfDiff_cusp_frickeGL_smul` (`f(−1/(Nz)) = −Nz²f(z)`); **`L_twistEight_one_eq_zero`** (sign `−1` when `χ₋₈(−N) = −1`, through Birch's twisting lemma at level `N` of 1.285); **`weakBSD_of_twist`**.
  - `LFunction19.lean`: **`LFunction_M19`** (`aₙ(M19) = χ₋₈(n)aₙ(19a1)` for every `n`), modularity of `M19` by `f₁₉ ⊗ χ₋₈`, `exists_isContinuationOn_univ_M19`, **`continuation_M19_one_eq_zero`**, **`weakBSD_M19_of_deriv_ne_zero`**. `LFunction17.lean`: `frobeniusTrace_M17_zmod`, `L_twist17_one_eq_zero`, `weakBSD_M17_of_two_of_deriv_ne_zero`.
  - Review: merged clean (0047c97); build under a 10 GB cap (seven modules compiled fresh, peak 5.9 GB, no warnings in the folder); all 95 declarations on the standard axioms (scan over the modules' constants); four light `decide +kernel` checks over `𝔽₃` in `Twist19.lean`; no existing file changed; the script passes, and an independent PARI check here agrees (`elltwist(E, −8) ≅ M`, conductors, rank 1, torsion `ℤ/2` and `0`, root numbers `−1`, `(9, 19)` and `(−3, 85)` on the curves).
- **Statement.** The quadratic twists by `−8` of 17a1 and 19a1 have rank exactly one, with `Ш[p] = 0` for every odd `p` (17a1) and every `p ≥ 5` (19a1), and `M19(ℚ)` is generated by `(9, 19)`. Their `L`-functions are the twists of the newforms of 17a1 and 19a1 by `χ₋₈`, entire, with `L(M, 1) = 0`. Weak BSD for `M19` holds given `L′(f₁₉ ⊗ χ₋₈, 1) ≠ 0`, and for `M17` given that and `a_{2ᵏ}(M17) = 0`. No Gross–Zagier formula and no class number enter: the rank and `Ш[p]` come down from `K = ℚ(√−2)`, where Kolyvagin applies to `E`.
- **Classical link.** Kolyvagin (1990) for `E/K`; the decomposition `E(K) ⊗ ℚ = E(ℚ) ⊗ ℚ ⊕ E^D(ℚ) ⊗ ℚ` and its Selmer analogue for odd `p` (recalled); the root number of a twist `w(f ⊗ ψ) = w(f)ψ(−N)` (Birch, Atkin–Li 1978). The links made here: the minus part of the Heegner point on `E` over `K`, used in 1.287 only to show `y_K ∉ pE(K)`, gives a subgroup of finite index in the twist's Mordell–Weil group: `2·(9, 19)` for 19a1, of index 2, and `(−3, 85)` for 17a1, a generator modulo torsion by PARI; and the descent of rank one and `Ш[p]` to the twist is one general theorem.
- **Could parallel.** Every Heegner field `K = ℚ(√D)` of a curve in the corpus with a Kolyvagin system: the twist `E^D` then has rank 1 and `Ш[p] = 0` at the primes of the system, once a point of infinite order on `E^D(ℚ)` is given (it is the minus part of `y_K`). The general L-function file applies with `χ_D` in place of `χ₋₈`.
- **Open.** `L′(f ⊗ χ₋₈, 1) ≠ 0` at levels 1088 and 1216 (numerically `2.5250…` and `1.7390…`; the certification of 37a1 in `Rank37Derivative.lean` is specific to level 37); `a_{2ᵏ}(M17) = 0`, which needs the minimality of `M17` at 2 (`v₂(Δ) = 18`, beyond Tau Ceti's criteria); `Ш[2]` of both twists and `Ш[3]` of `M19`; the exact generator of `M17(ℚ) = ℤ·(−3, 85) ⊕ ℤ/2`. (Update 15 Dec 2026: done in 1.296 except `Ш(M19)[2]` and `Ш(M19)[3]`.)

### 1.295 Genocchi's families of non-congruent numbers by a general 2-isogeny descent, and weak BSD for three infinite families of congruent number curves

- **Status.** Proved in Lean (15 Dec 2026; standard axioms only; agent of the deep run, reviewed here), `TauTrack/CongruentDescent/`, 12 modules, 2,875 lines; account `docs/CONGRUENT-DESCENT.md`; script `scripts/numerics/congruent_descent_check.py`. Here `E_n : y² = x³ − n²x` is the corpus's `congruentCurve n` and `p, q` are primes.
  - `KernelDescent.lean`, `RankBound.lean` (general): for `E_{a,b} : y² = x(x² + ax + b)` with `b` not a square, **`two_pow_finrank_mul_natCard_le`**: `2^{rank}·#E(ℚ)[2] ≤ #S₁·#S₂`, where `S₁`, `S₂` contain the squarefree `d` for which the quartics of the 2-isogeny and of its dual are soluble at every place (`natCard_range_kummerMap_dual_le` for any degree-2 isogeny killing `(0, 0)`). With 1.293 this completes the 2-isogeny descent over `ℚ`: from local solubility to the rank.
  - `LocalObstructions.lean`, `CongruentRank.lean`: four local criteria for `N² = dM⁴ + (b/d)e⁴` (unit, ramified, 2-adic modulo 16, real) and **`finrank_congruentCurve_eq_zero_of_local`**.
  - `RankFamilies.lean`, `RankFamiliesPQ.lean`: rank 0 and **`¬ IsCongruentNumber n`** for (F1) `n = p ≡ 3 (mod 8)`, (F2) `n = 2p`, `p ≡ 5`, (F3) `n = pq`, `p ≡ q ≡ 3`, (F4) `n = 2pq`, `p ≡ q ≡ 5 (mod 8)`, `p ≠ q` (F4 for both values of `(p/q)`, by quadratic reciprocity): `not_isCongruentNumber_of_prime_three_mod_eight`, `not_isCongruentNumber_two_mul_of_prime_five_mod_eight`, `not_isCongruentNumber_of_primes_three_mod_eight`, `not_isCongruentNumber_of_primes_five_mod_eight`.
  - `TernaryCount.lean`, `TunnellFamilies.lean`, `TunnellPQ.lean`: Tunnell's coefficient by counting solutions under sign changes: `tunnellCoeff p ≡ 2 (mod 4)` (F1), `tunnellCoeff (2p) ≡ 2 (mod 4)` (F2), **`tunnellCoeff_mod_eight_of_primes_three_mod_eight`** (`≡ 4 (mod 8)`, F3, by the involution `(x, y, z) ↦ (x, 2z, y/2)` and the composition of `p = a² + 2b²`, `q = c² + 2d²`); existence of `x² + 2y² = p` by Thue's pigeonhole and uniqueness by Euler's identity.
  - `WeakBSDFamilies.lean`, `WeakBSDFamiliesPQ.lean`: **`weakBSD_congruentCurve_of_tunnellCoeff_ne_zero`** (rank 0 and `c(n) ≠ 0` give `FormalConjectures.WeakBSD` for `E_n`, through 1.285), and **`weakBSD_congruentCurve_of_prime_three_mod_eight`**, **`weakBSD_congruentCurve_of_prime_five_mod_eight`** (for `E_{2p}`), **`weakBSD_congruentCurve_of_primes_three_mod_eight`**, with no hypotheses beyond the family.
  - `TunnellPQFive.lean` (F4): `tunnellCoeff (2pq) ≡ 4 + 4P₈ (mod 8)` with `P₈ = #{x, y, z > 0 : x² + 4y² + 8z² = pq}`, and `weakBSD_congruentCurve_of_primes_five_mod_eight_of_even` given `P₈` even. That input is true numerically (253 pairs below 450, checked here) and does not contain the conclusion; it is not proved.
  - Review: merged clean (478554e); build under a 10 GB cap (twelve modules compiled fresh, peak 6.0 GB, no warnings in the folder); all 123 declarations on the standard axioms; no `decide +kernel`; no existing file changed; the script passes (PARI: root number `+1` and `ellrank` upper bound 0 on samples of all four families).
- **Statement.** Genocchi's four families of non-congruent numbers follow from one general 2-isogeny descent and four local criteria. For every prime `p ≡ 3 (mod 8)`, every `2p` with `p ≡ 5 (mod 8)` and every `pq` with `p ≡ q ≡ 3 (mod 8)`, the curve `E_n` has rank 0, `L(E_n, 1) ≠ 0`, and weak BSD holds, with no hypotheses. For `2pq`, `p ≡ q ≡ 5 (mod 8)`, rank 0 and non-congruence hold, and weak BSD follows from the parity of one count of representations.
- **Classical link.** Genocchi (1855), recalled; the 2-isogeny descent (Cassels; Silverman X.4); Tunnell (1983); the 2-adic valuation of `L(E_n, 1)` (Zhao; Tian–Yuan–Zhang 2017), recalled. Classically, weak BSD on such families goes through Coates–Wiles (`L(E_n, 1) ≠ 0` ⇒ rank 0) once `L(E_n, 1) ≠ 0` is known. The link made here: no Coates–Wiles and no Euler system. The algebraic side is a general 2-isogeny descent; the analytic side is Tunnell's formula (reached through Gross's quaternion method, 1.285) and the residue of `c(n)` modulo 4 or 8, read off orbits of sign changes on ternary representations.
- **Could parallel.** Other families of `n` with minimal 2-Selmer group (Monsky's matrices, recalled), where `c(n)/2^k` should be odd with `k` the number of odd prime factors; the twists `E_n` of other CM curves (`y² = x³ + n`, Mordell's curves) through the same descent where they have a rational 2-torsion point.
- **Open.** The parity of `P₈` in F4 (two routes in `docs/CONGRUENT-DESCENT.md` §7: an involution on the embeddings of the order `U`, or `P₈ = ½ Σ_z r′(pq − 8z²)` over the ideals of `ℤ[i]`); `Ш[φ] = Ш[φ̂] = 0` on the families (true by hand: the Selmer sets equal the torsion images); the sign `+1` in the classes 1, 2, 3. (Update 15 Dec 2026: the parity, `Ш[φ] = Ш[φ̂] = Ш[2] = 0` and the sign `+1` are done in 1.298.)

### 1.296 A certified `L′(f, 1) ≠ 0` for any weight-2 newform with root number `−1`, and weak BSD for the twists by `−8` of 17a1 and 19a1

- **Status.** Proved in Lean (15 Dec 2026; standard axioms only; agent of the deep run, reviewed here), nine new files in `TauTrack/TwistFamily/` (3,454 lines), account `docs/TWIST-FAMILY.md`, script `scripts/numerics/twist_family_check.py` (75 exact checks). `M17 = [0,0,0,−44,7120]` and `M19 = [0,−2,0,−36,118]` are the twists of 1.294.
  - `JBounds.lean`, `DerivSeries.lean` (general): for `J(y) = ∫₁^∞ log t · e^{−yt} dt = E₁(y)/y`, rational lower bounds by dyadic chords of `log` and upper bounds by tangents. **`hasDerivAt_L_series`**: for any `F : CuspForm Γ 2` with `Γ` arithmetic, `1 ∈ Γ.strictPeriods`, `F(−1/(Nz)) = Nz²F(z)` (sign `−1`), real coefficients `c m` and `|c m| ≤ Cm²`, `L′(F, 1) = 2x Σ_m c m · J(mx)`, `x = 2π/√N`, and `Λ_N(1) = 0`. **`deriv_L_ne_zero_of_certificate`**: `L′(F, 1) ≠ 0` from a finite rational certificate (exact coefficients up to `K`, one lower bound for `J(x)`, upper bounds for `J(mx)` where `c m < 0`, a geometric tail).
  - `TwistDeriv.lean`: **`twistEight_fricke`** (Birch's twisting lemma with `χ₋₈(−N) = −1`: the twist is fixed by `W_{64N}`), `abs_LFunction_le_sq` (`|aₙ| ≤ n²` for every curve over `ℚ`, from the corpus's Hasse bound), `deriv_L_twistEight_eq`.
  - `Deriv19.lean`, `Deriv17.lean`: `a₁, …, a₂₅` from point counts over `𝔽_p`, `p ≤ 23` (one light `decide +kernel` per prime), the Hecke recursion and multiplicativity; certificates `J(x) ≥ 7.0175` (true value `7.2646`) at level 1216 and `≥ 6.4138` (true `6.6290`) at level 1088. **`deriv_L_twist19_ne_zero`**, `analyticOrderAt_L_twist19 = 1`, **`weakBSD_M19`**; the same four for 17, ending in **`weakBSD_M17`**, both `FormalConjectures.WeakBSD` with no hypotheses.
  - `AdditiveMinimal.lean`, `Minimal17.lean`: `LFunction_baseChange_prime_pow_succ_of_isMinimal` (`a_{pᵏ} = 0` at an additive prime for any `v_p(Δ)`, given minimality), **`isMinimal_M17_two`** (Tate's step 11 and a congruence modulo 8, `v₂(Δ) = 18`), so `LFunction_M17 : a_n(M17) = χ₋₈(n)·a_n(17a1)` unconditionally.
  - `Generator17.lean`: **`torsion_M17`** and `M17(ℚ) = ℤ·(−3, 85) ⊕ ℤ/2·(−20, 0)` (`zmultiples_Pm17_sup_zmultiples_T2_eq_top`, `…_inf_…_eq_bot`), through a general criterion `sup_torsion_eq_top_of_forall_prime_nsmul_ne`; `2Q = T` would need a tangent slope with `ℓ² ∈ {8, −128}`.
  - `ShaTwo17.lean`: **`card_selmerGroup₂_modelM17_eq_four`**, **`sha_torsionBy_two_M17`**, and `sha_torsionBy_prime_M17 : ∀ p prime, Ш(M17)[p] = 0`, by the étale 2-descent template of `Selmer17a1.lean` transported along a field isomorphism (only the 17-adic condition is needed, `−2` being a square in `ℚ₁₇`).
  - Review: merged clean (7e6458a); all sixteen TwistFamily modules build under a 10 GB cap (peak 6.1 GB, no warnings in the folder); all 449 declarations on the standard axioms; script passes. Independent PARI check: conductors 1088 and 1216, `M17` minimal, `M19` minimal up to `x ↦ x + 1`, `ellrank` bounds `[1, 1]` for both, `2x Σ aₘJ(mx)` = `lfun′` to 16 digits, `(−3, 85)` saturated.
- **Statement.** For the twists `M` by `−8` of 17a1 and 19a1, the rank and the order of vanishing of `L(M, s)` at `1` are both one. For `M17`, in addition, `Ш[p] = 0` for every prime `p` and `M17(ℚ)` is known exactly. The certificate for `L′ ≠ 0` is general: any weight-2 cusp form of root number `−1` with real coefficients needs only its first coefficients and a handful of rational bounds.
- **Classical link.** The series `L′(f, 1) = 2 Σ (aₙ/n) E₁(2πn/√N)` (Buhler–Gross–Zagier; Cremona's algorithms, recalled); Birch's twisting lemma; Tate's algorithm. Weak BSD in rank one classically goes through Gross–Zagier for the non-torsion Heegner point; here the point is explicit (1.294), so the analytic side needs only one certified inequality. The rank-one leading coefficient (strong BSD) still needs Gross–Zagier or an equivalent exact identity.
- **Could parallel.** Rederive the 37a1 certificate of `BSDLadder/Rank37Derivative.lean` from `deriv_L_ne_zero_of_certificate`; other twists `E ⊗ χ_D` with `χ_D(−N) = −1` of the ten curves of 1.293; the same series with `G₂` for second derivatives (389a1).
- **Open.** `Ш(M19)[2]` (two routes in `docs/TWIST-FAMILY.md` §4: a 19-adic 2-descent with the Cubic76 field, or through the 3-isogenous twist of 19a3 once `Ш` is shown functorial under isogenies) and `Ш(M19)[3]`; the regulator, the real period and the leading coefficient (PARI: the BSD quotient is `1` to 37 digits for both curves). (Update 15 Dec 2026: `Ш(M19)[2] = 0` and the 37a1 rederivation in 1.299; `Ш(M19)[3]` remains.)

### 1.297 Heegner points through a pair of charts that the Fricke involution separates, and strong BSD for 37b1

- **Status.** Proved in Lean (15 Dec 2026; task T011, Gemini; reviewed here; pull request 28), `TauTrack/HeegnerDenom/`, 13 modules, 8,593 lines; report `tasks/done/T011-heegner-beyond-genus-one-37b1.md`; script `scripts/numerics/heegner_denom_37b1.py`. `37b1 = [0, 1, 1, −23, −50]` (`E37bQ`).
  - `Bridge.lean` (general): **`DenomBridge N W`**, a `PeriodBridge` whose coordinates are `x = A/d²`, `y = C/d³` with `A, C, d ∈ IsGamma0Fn N ℚ` and the weighted Weierstrass equation on `ℍ` (`ofModularBridge` with `d = 1`; `ofPolyJ` for `d = D(j)`). **`FrickeBezout`**: functions `u, v ∈ IsGamma0Fn N ℚ` and `m ≠ 0` with `u·d + v·(d ∘ w_N) = m`; constructors `ofEtaUnit` (`t·(t ∘ w_N) = c₀`, `d = t − a`, `u = t ∘ w_N`, `v = a`, `m = c₀ − a²`) and `ofPolyJLinear` (`d = j − j₀` with `Φ_N(j₀, j₀) ≠ 0`); `d_ne_zero_or_fricke`.
  - `HeegnerValues.lean`, `FrobCongDenom.lean`, `SystemDenom.lean` (general): the point `FrickeBezout.point` at every CM point from whichever chart is defined; Shimura reciprocity (`artin_smul_point`); the Hecke relation for any `PeriodBridge` (`PeriodBridge.sum_param_primitiveReps_of_heckeT`); the Frobenius congruence in two charts (`valuation_eq_one_or_of_bezout`, `frob_cong_denom_nonempty`, `frob_cong_denom_singleton`); **`ringClassHeegnerPointsOfDenomBase`**, a Heegner system with the finite excluded set `denomBadPrimes` (`finite_denomBadPrimes`), discharging (S1)–(S5).
  - `Cert37bShells.lean`, `Cert37b.lean`, `Instance37b.lean`: the 37b1 instance with `t = (η(τ)/η(37τ))²`, `t·(t ∘ w₃₇) = 37`, `d = t + 1` (`t(P) = −1` at the non-cuspidal pole `P`), `m = 36` (`frickeBezout37b`); Sturm certificates in weights 16, 22, 24 (bounds 50, 69, 76).
  - `BasePoint37b.lean`, `Saturation37b.lean`, `System37b.lean`: `y_K = ((−13 − ω)/4, (−17 + 3ω)/8)` over `ℚ(√−7)`, `ω = (1 + √−7)/2` (the point of 1.292); **`yK37b_not_mem_nsmul`** for every odd prime, through the minimal twist `[0, −1, 1, −1143, 14790]` with generator `(16, −19)`, height doubling and four sieve blocks; `ringClassHeegnerPoints37b`.
  - `ShaTwo37b.lean`, `ShaThree37b.lean`: `finrank_point_E37bQ` (rank 0) and **`sha_torsionBy_two_E37bQ`** by a 2-descent on `37b3` (`Cubic148`) transferred along the Vélu 3-isogeny `37b3 → 37b1`; **`sha_torsionBy_three_E37bQ`** by the odd-degree descent of 1.293 (`3¹² ≢ 1 (mod 37)`).
  - `StrongBSD37b.lean`: **`strongBSD_curve37b1 : FormalConjectures.StrongBSD E37bQ.toAffine`**, `sha_E37bQ_eq_bot`, `birchSwinnertonDyer_E37bQ`, all with no hypotheses, by `Bridge37b.strongBSD_curve37b1_of_heegner` (1.292).
  - Review: merged clean (9b35996); the thirteen modules build under a 10 GB cap (peak 6.7 GB, no warnings); all 657 declarations on the standard axioms; no existing Lean file changed; script passes. Independent PARI check: conductor 37, `c₃₇ = 3`, torsion `ℤ/3`, rank 0, BSD quotient 1; `y_K` on the curve, of infinite order, `y_K + ȳ_K = (8, 18)` of order 3; the twist by `−7` has minimal model `[0, −1, 1, −1143, 14790]`, conductor 1813, rank 1, `(16, −19)` saturated; the Vélu image of `37b3` by `⟨(1, 0)⟩` is `[0, 1, 1, −23, −50]`.
- **Statement.** Strong BSD holds for 37b1, whose modular parametrisation `X₀(37) → 37b1` has a pole at a non-cuspidal point of `ℍ`. The Heegner construction needs no holomorphic model. Two charts cover every CM point modulo every prime outside a finite set, because the Fricke involution moves the pole off itself, and an identity `u·d + v·(d ∘ w_N) = m` makes that separation arithmetic.
- **Classical link.** Heegner points and Kolyvagin's theorem for every modular curve (Gross–Zagier, Kolyvagin; Gross, *Kolyvagin's work*, recalled) read `φ(τ_c)` analytically, so the poles never arise. In coordinates, the finite excluded set comes from a Bézout identity between `d` and `d ∘ w_N`. This replaces the supersingular-density argument that the corpus's earlier design (`docs/SCALING-UP.md` S1, routes (a)–(c)) needed. The eta quotient `t = (η/η₃₇)²` is the Hauptmodul-type unit of `X₀(37)` (Ogg, recalled).
- **Could parallel.** 73a1 (`w₇₃` moves the two poles to `φ⁻¹(T₀)`; `ofPolyJLinear` extended to a quadratic `D(j)` by a resultant, per Gemini's notes); the other curves of `docs/SCALING-UP.md` §2 where `w_N` moves the poles; a third chart (a Hecke or Atkin–Lehner operator other than `w_N`) for 67a1, where the pole `P₋₆₇` is fixed by `w₆₇`.
- **Open.** 37a1's strong BSD (rank one: the leading coefficient needs Gross–Zagier or an exact height identity); 67a1; a general theorem over the curves of §2.

### 1.298 The fourth Genocchi family by Rédei's criterion and Gauss's three-squares theorem; `Ш(E_n)[2] = 0` on the four families; the root number of `E_n`

- **Status.** Proved in Lean (15 Dec 2026; standard axioms only; agent of the deep run, second round, reviewed here), `TauTrack/CongruentDescent/`: five new modules (1,286 lines) and small additions to `CongruentRank`, `RankFamilies`, `RankFamiliesPQ` (statements and names kept); account `docs/CONGRUENT-DESCENT.md` §8–§11.
  - `ClassNumberParity.lean`: **`card_classGroup_mod_eight_of_primes_five_mod_eight`**, `h(−8pq) ≡ 4 (mod 8)` for primes `p ≡ q ≡ 5 (mod 8)`, `p ≠ q`: `Cl[2] = {1, a, b, ab}` from the ramified primes over 2 and `p`, none a square by the genus characters (`χ₋₈(b) = (−2/p) = −1`, `χ_p(a) = −1`), then `card_mod_eight_eq_four_of_twoTorsion` (`|G[2]| = 4`, `G[2] ∩ G² = 1` ⇒ `|G| ≡ 4 (mod 8)`); built on `GrossGenus/` (`isSquare_iff_forall_genusChar_eq_one`). **`card_vec3_eq_twelve_mul_classNumber`**: `r₃(N) = 12h(−4N)` for `N ≡ 1, 2 (mod 4)` with `−4N` fundamental, from the corpus's Gauss theorem (`S73.LegendreThreeSquares`).
  - `ParityFive.lean`: `card_vec3_two_mul_eq` (`r₃(2m) = 6·#{x² + 4y² + 8z² = m}` for `m ≡ 1 (mod 8)`, by three bijections), hence `#{x² + 4y² + 8z² = pq} = 2h(−8pq) = 8 + 8P₈`; **`even_ncard_eight_of_primes_five_mod_eight`**, `tunnellCoeff_two_mul_ne_zero_of_primes_five_mod_eight`, and **`weakBSD_congruentCurve_of_primes_five_mod_eight`** with no extra hypothesis.
  - `ShaDescent.lean` (general): **`shafarevichTateGroupKer_twoIsogeny_eq_bot`**: for `E_{a,b}` with `b` not a square, `#S₁·#S₂ ≤ 2^{rank}·#E(ℚ)[2]` gives `Ш[φ] = Ш[φ̂] = 0`; `eq_zero_of_two_nsmul_of_shafarevichTateGroupKer` (`Ш[φ] = Ш[φ̂] = 0` ⇒ `Ш[2] = 0` for `φ` of degree 2).
  - `ShaFamilies.lean`: `sha_congruentCurve_two_eq_zero_of_local` and `sha_two_congruentCurve_of_prime_three_mod_eight`, `…_of_prime_five_mod_eight`, `…_of_primes_three_mod_eight`, **`…_of_primes_five_mod_eight`**: `Ш(E_n)[2] = 0` on all four families.
  - `RootNumber.lean`: **`exists_cuspForm_congruentCurve_functional_equation`**: for squarefree `n`, a cusp form of weight 2 on `Γ₁(M)`, `M = 32n²` (`n` odd) or `16n²` (`n` even), whose coefficients are those of `L(E_n, s)`, with completed `L`-function satisfying `Λ(2 − s) = ±Λ(s)`, sign `+1` exactly for `n ≡ 1, 2, 3 (mod 8)`; `_plus` for those classes. Birch's lemma on `f₃₂ ⊗ χ_D` and `(f₃₂ ⊗ χ₈) ⊗ χ_D`.
  - Review: merged clean (a0e1105); the seventeen modules of the folder build under a 10 GB cap (peak 6.0 GB, no warnings); all 169 declarations on the standard axioms; no `decide +kernel`; the script passes. Independent check: `h(−8pq) ≡ 4 (mod 8)`, `r₃(2pq) = 12h` and `#{x² + 4y² + 8z² = pq} = 2h` on 91 pairs below 260 (PARI `qfbclassno`, direct counts); PARI root numbers and conductors of `E_n` for squarefree `n < 300` match the theorem.
- **Statement.** For all four of Genocchi's families, `n` is not congruent, `L(E_n, 1) ≠ 0`, weak BSD holds and `Ш(E_n)[2] = 0`, with no hypotheses beyond the family. For every squarefree `n`, the root number of `E_n` is `+1` exactly when `n ≡ 1, 2, 3 (mod 8)`.
- **Classical link.** Rédei's criterion for the 4-rank of the class group (1934, recalled), Gauss's theorem on sums of three squares (1801, recalled), and the genus characters of `GrossGenus/`. The link made here: the parity of a ternary count in Tunnell's coefficient is the 4-rank of `Cl(ℚ(√−2pq))`. Tian–Yuan–Zhang (recalled) relate the 2-adic valuation of `L(E_n, 1)` to the 4-rank of `Cl(ℚ(√−n))` in general; here `ℚ(√−n) = ℚ(√−2pq)` and the relation is reached by counting.
- **Could parallel.** The general parity law for squarefree `m ≡ 1 (mod 8)` (computed on 1,209 values in `docs/CONGRUENT-DESCENT.md` §8: `P₈(m) ≡ #{x² + 64y² = m} + [m = pq, p ≡ q ≡ 3 or 5 (mod 8)]` modulo 2, Gauss's biquadratic criterion for primes); other families of `n` with minimal 2-Selmer group (Monsky's matrices, recalled).
- **Open.** The finiteness of `Ш(E_n)` and its order (`Ш[p]` for odd `p`) on the families; the general parity law; strong BSD for a family of `E_n`.

### 1.299 `Ш(M19)[2] = 0` by a 19-adic 2-descent, and 37a1's `L′(f, 1) ≠ 0` from the general certificate

- **Status.** Proved in Lean (15 Dec 2026; standard axioms only; agent of the deep run, third round, reviewed here), two new files in `TauTrack/TwistFamily/`: `ShaTwo19.lean` (1,388 lines) and `Deriv37.lean` (241 lines); account `docs/TWIST-FAMILY.md` §3–§4; script items 9–11 (108 exact checks).
  - `ShaTwo19.lean`: **`card_selmerGroup₂_M19_eq_two`**, **`sha_torsionBy_two_M19`** (`Ш(M19)[2] = 0`), and `sha_torsionBy_prime_M19 (hp3 : p ≠ 3)`. The étale algebra is the field `Cubic76`, `θ = (4T² + 9T − 120)/19`, with `(19) = 𝔭²𝔮`, `𝔭 = (θ + 3)`, `𝔮 = (4θ + 3)`. On `M19(ℚ₁₉)` the value `x − e` (`e` the 19-adic root) has even valuation, and `additive_eq_of_two_primes` gives even valuations at `𝔭` and `𝔮`. So `Sel₂ ⊆ A(∅, 2)` (order 4), and the norm of `−1` cuts it to 2. No condition at 2 or at the real place is used.
  - `Deriv37.lean`: **`deriv_L_newform37_ne_zero_cert`**, `analyticOrderAt_L_newform37_cert`, `analyticRank_newform37_cert`, `deriv_L_newform37_eq_cert`, of the same types as `Rank37.deriv_L_newform37_ne_zero` and its companions (checked by `rfl` on the types). The certificate of 1.296 at level 37 uses only `a₁ = 1`, `a₂ = −2`: `J(x) ≥ 0.18721` (true `0.2010`), `2J(2x) ≤ 0.0595` (true `0.0432`), tail `≤ 0.0657`, `x = 2π/√37`.
  - Review: merged clean (b6b1fec); both modules build under a 10 GB cap (peak 5.9 GB, no warnings); 132 declarations on the standard axioms; script passes. Independent PARI check: the isogeny class of `M19` is `{[0,1,0,−37,81], [0,1,0,−3077,64681], [0,1,0,3,1]}` (degrees 3), all with trivial torsion and rank 1; the series `2x Σ aₘJ(mx)` equals `L′(37a1, 1) = 0.30599977…`.
- **Statement.** For `M19`, the twist by `−8` of 19a1, `Ш[p] = 0` for every prime `p ≠ 3`. For 37a1 the analytic rank one follows from the general certificate of 1.296 in 241 lines, against 763 for the level-37 proof (`Rank37Derivative.lean`, `Rank37Integrals.lean`).
- **Classical link.** 2-descent through the étale algebra `ℚ[T]/(f)` (Cassels; Schaefer–Stoll, recalled); the series for `L′(f, 1)` as in 1.296.
- **Could parallel.** The old files are not retired. Most of their 79 declarations are general Mellin and `J`-integral lemmas used by the 389 chain (`Rank389Mellin`, `Rank389Factor`), by 37b (`Rank37bValue`), by `GenusOnePositive` and by the certificate of 1.296 itself; only the level-37 certificate would go. New levels use `deriv_L_ne_zero_of_certificate`.
- **Open.** `Ш(M19)[3]`. Every curve in the class has a twisted 3-kernel (`ℤ/3 ⊗ χ₋₈` and `μ₃ ⊗ χ₋₈`), so the odd-degree descent of 1.293, which needs a rational kernel point and prime-power discriminant, does not apply. A construction sheet for a twisted Direction A (`H¹(ℚ, μ₃ ⊗ ψ)` inside `F*/F*³` for `F = ℚ(√−2)`, `ℚ(√6)`; the isogeny over `ℚ` from a Galois-stable kernel; local facts at 3 and 19) is in `docs/TWIST-FAMILY.md` §4.3, estimated at 2,000 lines. Also open: the general twist theorem over any `χ_D` (needs `TwistLFunction.lean` generalised from `χ₋₈`).

### 1.300 Charts for Heegner points: the Fricke chart sees the functional equation, Hecke charts see the Euler product (proposed)

- **Status.** Proposed, 15 Dec 2026 (owner's side chat, reviewed here); not proved. The identity it rests on is proved: `PeriodBridge.sum_param_primitiveReps_of_heckeT` (`HeegnerDenom/HeegnerValues.lean`, T011): for any `PeriodBridge N W` (poles allowed) and prime `ℓ ∤ N` with `T_ℓ f = a_ℓ f`, `Σ_{A ∈ primitiveReps ℓ} φ(A·τ) = a_ℓ·φ(τ)` as points of `W`. Task T014.
- **Statement.** Let `φ : X₀(N) → E` have coordinates `x = A/d²`, `y = C/d³` with `d = D(j)` (or `D(t)` for an eta unit). The Heegner construction needs, at every CM point `c` and every prime `w` outside a finite set, a chart in which `φ(c)` reduces well modulo `w`.
  - **Fricke chart** (1.297, T011, T012). `u·d + v·(d ∘ w_N) = m` holds iff `w_N` moves the zeros of `d` off themselves. For the poles this is `T₀ = φ(0) ≠ O`, i.e. `E` carries part of the cuspidal class `(0) − (∞)` of order `num((N − 1)/12)` (the Eisenstein side). This reaches 37b1, 73a1, 89b1 and 113a1, and not 67a1 or 109a1.
  - **Hecke chart at `ℓ`.** The identity `U(j)·D(j) + V(j)·R(j) = m` holds in `ℚ[j]`, where `R(X) = Res_Y(Φ_ℓ(X, Y), D(Y)) = ∏_A D(j ∘ A)` up to a constant, iff no zero of `d` is `ℓ`-isogenous to a zero of `d`. Then at `c` either `d(c)` is a `w`-unit, or every `d(A·c)` is. In the second case `a_ℓ·φ(c) = Σ_A φ(A·c)` reduces well. The Frobenius congruence (S3) then holds after multiplication by `a_ℓ`, which is enough modulo `p` whenever `p ∤ a_ℓ`: `a_ℓ·δ = 0` and `p ∤ a_ℓ` give `δ ∈ pE(𝔽_w)`.
  - **Expected reach.** For a CM zero `P`, `Φ_ℓ(j(P), j(P)) = 0` exactly when `ℓ` is a norm from the CM order. So some `ℓ` always separates, and two values of `ℓ` with coprime `a_ℓ` serve every `p`. The aim is one theorem: at prime level, every pole fibre is separated by `w_N` or by some `T_ℓ`, giving strong BSD for every rank-0 optimal curve of prime level from certified finite data.
- **Checked (PARI, 15 Dec 2026).** `j(P₋₆₇) = −147197952000`, and `Φ_ℓ(j₋₆₇, j₋₆₇) = 0` for `ℓ = 17, 19, 23` (the primes `< 30` that `x² + xy + 17y²` represents) and `≠ 0` for `ℓ = 2, …, 13`. `a₂(67a1) = 2` is invertible modulo every odd `p`, and `a₂(109a1) = 1` modulo every `p`. Not yet checked: the other poles at 67 (a conjugate pair) and at 109.
- **Classical link.** The Eichler–Shimura relation `T_ℓ ≡ Frob + Ver` and the compatibility of Hecke correspondences with reduction at primes not dividing `ℓN`; Gross–Zagier and Kolyvagin read `φ(τ_c)` analytically and never meet the poles (recalled). The new link is that the arithmetic obstruction (the denominator) is removed by whichever symmetry of `L(f, s)` moves the bad fibre: the functional equation (`w_N`) when `E` meets the Eisenstein ideal, and the Euler factor at `ℓ` (`T_ℓ`) otherwise.
- **Could parallel.** Heegner systems on Shimura curves, where there are no cusps and every coordinate has poles; higher-weight Heegner cycles.
- **Open.** Everything beyond the identity: the Hecke–Bézout constructor, the Frobenius congruence in a Hecke chart, and the instances 67a1 and 109a1. (S3) with a multiplier prime to `p` is not an obstacle (traced 15 Dec 2026): the only use of (S3) ends in `exists_nsmul_eq_of_quadFrob_combo` (`Kolyvagin/FiniteSingular.lean:479`), a statement in `C(𝔽_{w²})/p`. Applying it to `k•P` and inverting `k` modulo `p` absorbs the multiplier.

### 1.301 One matrix for every congruent number: Monsky's matrix, and Iskra's family (15 Dec 2026)

- **Status.** Proved in Lean (15 Dec 2026; standard axioms only; no named inputs). Task T015, built here by two agents and the reviewer (`tasks/done/T015-monsky-matrix-iskra.md`). All files are in `CongruentDescent/`:
  - descent side: `MonskyMatrix`, `FullDescentLocal`, `FullDescent`, `MonskyRows`, `MonskyDescent`;
  - matrix side: `MonskyBasic`, `MonskyIskra`, `MonskyGenocchi`, `RankParity`, `MonskyParity`;
  - `Iskra`.

  The main theorems:
  - **`natCard_selmerGroup_le_pow`**: `#Sel₂(E_n) ≤ 2^{2 + 2k − rank M_n}` for every squarefree `n`, through the full 2-descent (Tau Ceti's `twoTorsionCharacter`, two characters of `E[2]`).
  - **`monsky_criterion`**: `det M_n ≠ 0` gives rank `0`, `n` not congruent, and `Ш(E_n)[2] = 0`.
  - **`iskra_criterion`**, for every `k`, and **`iskra_2451`**.
  - Genocchi's F1–F4 as invertible matrices (`MonskyGenocchi`).
  - **`monskyCorank_mod_two_eq_zero_iff`**: `2k − rank M_n` is even iff `n ≡ 1, 2, 3 (mod 8)`. Its proof uses the rank parity of symmetric matrices over `𝔽₂` and Tau Ceti's even rank of alternating forms.
  - Not formalised: Monsky's equality (local solubility). Without it, the parity law is a statement about the matrix; with it, it becomes the 2-parity of `E_n`.
- **Statement.** For squarefree `n` with odd part `p₁⋯p_k`, `dim Sel₂(E_n) = 2 + 2k − rank M_n`, where `M_n ∈ M_{2k}(𝔽₂)` is built from the additive Legendre symbols `[p_j/p_i]`, `[2/p_i]`, `[−1/p_i]` and `[−2/p_i]` (Monsky, appendix to Heath-Brown 1994, recalled; formula in T015). When `M_n` is invertible: rank `0`, `n` not congruent, `Ш(E_n)[2] = 0`.
- **Checked (PARI, 15 Dec 2026).** `ell2cover` agrees for all 606 squarefree `n < 1000` (`scripts/monsky_matrix_check.py`). The parity of `2k − rank M_n` is even exactly for `n ≡ 1, 2, 3 (mod 8)`, with no exception below 2000; this is the sign of 1.298.
- **What it changes.** Genocchi's four families (1.295) become four instances, and Iskra's family (any number of primes `≡ 3 (mod 8)` in a Legendre chain) is a fifth, infinite in the number of primes. A 2-isogeny descent cannot reach Iskra's family for odd `k ≥ 3`. For `n = 2451 = 3·19·43`, `Sel₂(E_n)` is minimal, but `Ш(E'_n)[2] ≅ (ℤ/2)²` on the isogenous curve `y² = x³ + 4n²x`. Only the full 2-descent sees the coupling between the two coordinates. This is the same pattern as 1.300: the rule appears once the right symmetry (here all of `E[2]`, not one kernel) is used.
- **Classical link.** Heath-Brown's distribution of `Sel₂(E_n)` and Monsky's matrix; Iskra 1996; Tian–Yuan–Zhang read the same Legendre data as genus theory of `ℚ(√−n)` (recalled). The new link in the corpus: one `𝔽₂`-matrix governs 2-Selmer, rank zero and, with Theorem 10.1, the 2-parity of the whole family.
- **Open.** Monsky's equality in Lean (Hensel's lemma at `p_i` and `2`), which turns the parity law into Selmer parity. The analytic side for invertible `M_n` (`c(n) ≠ 0`), done for F1–F4 through `c(n) mod 8` (1.295, 1.298). `n` with `Ш(E_n)[2] ≠ 0` (for example `41`) are beyond any 2-descent.

### 1.302 Siegel degree, diagonal jets and the order of vanishing are three separate axes (15 Dec 2026)

- **Status.** A structure, read from known theorems (recalled) and from the corpus. Details in `docs/RANK-AND-GENUS.md`.
- **Statement.**
  - Restrictions of Siegel forms to diagonals, and their jets in the off-diagonal variable, give special
    **values** (Böcherer, Ichino, Garrett, recalled). These see the sign and whether `L(E, 1) = 0`, but not the rank: 37a1 (sign `−1`) and 389a1
    (sign `+1`, rank 2) both have vanishing Böcherer sums.
  - The Siegel degree `g` matches the **codimension** of special cycles (Kudla's programme).
  - The **rank** `r` is the order of the `s`-jet, with `Reg` an `r × r` Gram determinant.
  - Over function fields both parameters appear separately: Feng–Yun–Zhang's higher Siegel–Weil formula reads
    the `r`-th derivative of the degree-`n` Eisenstein series as cycles on shtukas with `r` legs; Yun–Zhang
    treat `GL₂` (recalled).
- **In the corpus.**
  - The Klein/`Λ²` Cauchy–Binet identity of `OrbitalBocherer37.lean` is, over `ℝ`, the rank-two regulator
    `Reg = ĥ_{Λ²}(P₁ ∧ P₂)`.
  - The level-37 orbital vanishing is the lattice form of the sign `−1`.
  - The poles of T011–T014 are `X₀(N) ∩ ker(J₀(N) → E)`, governed by `T₀` (1.297, 1.300), not by `g₀`.
- **Classical link.** Kudla's programme, Gross–Kudla–Schoen and Yuan–Zhang–Zhang, Yun–Zhang, Feng–Yun–Zhang,
  and Darmon–Lauder–Rotger (the `p`-adic route to `Λ² E(ℚ)`), all recalled. The link named here: the corpus's
  level-37 `Λ²` machinery is already the language of rank-two regulators.
- **Open.**
  - Experiment E1: does the vanishing at 389 have a lattice explanation? The prediction is no, since the sign is `+1`.
  - Any construction over `ℚ` of the `r`-th derivative for `r ≥ 2`. No construction is known.
- **Update (15 Dec 2026, experiment E3).** `RankLattice/` (four files):
  - Cauchy–Binet for two and for `r` vectors over any commutative ring (`det_transpose_mul_mul_eq_sum_plucker`, `…_compound`), from Tau Ceti's `pairMinor_mul` and `compound_mul`. The corpus's integral identity of `OrbitalBocherer37` is the case `n = 4` (`det_gramMat2_eq_wedge2Gram_of_cauchyBinet`).
  - `Reg = ĥ(b₀)ĥ(b₁) − ⟨b₀, b₁⟩² > 0` in rank two. In every rank, `Reg` is a value of the exterior power of the Néron–Tate form.
  - `det Gram(Q) = [E(ℚ)/tors : ⟨Q⟩]²·Reg` for independent families of full size.
  - For 389a1, `ĥ(P₁)ĥ(P₂) − ⟨P₁, P₂⟩² = [E(ℚ) : ⟨(0,0), (−1,1)⟩]²·Reg`, with the index finite. That the index is `1` (saturation) is not proved; it needs explicit height bounds.
- **Update (15 Dec 2026, experiment E2).** Detail is in `RANK-AND-GENUS.md` §6. Script:
  `scripts/numerics/triple_product_rho_forced_zero.py`.
  - The forced zero `L(ψ_ρ³ ⊗ χ₋₄, 2) = 0` sits in a triple product of weight-2 forms:
    `L(E′ × E′ × E′, s) = L(g, s)·L(E′, s − 1)³`, exactly, where `g` is the newform of weight 4 and level 144.
  - The degree-3 object sees the same value and the same order (1) as degree 1. What the degree changes is the
    variety: three weight-2 curves instead of a Kuga–Sato variety.
  - Axis 2 is qualified. Degree equals codimension on the orthogonal Shimura variety, not on the variety that carries
    the motive.
  - A new link: the Koszul sign puts the piece outside `Λ³H¹(E′)`. On `X₀(432)³`, the oldform multiplicity 5 of `E_ρ`
    gives 10 copies, so a Gross–Kudla–Schoen candidate needs no CM. This is a prediction.
- **Update (15 Dec 2026, experiment E1).** See 1.304: the genus-2 sums factor through Gross's ternary lattices, so
  the vanishing at 389 is inherited from Gross's ternary relation and has no isometry behind it. Axis 1 is sharpened.

### 1.303 Strong BSD for the isogeny class 73a; Bézout charts from any polynomial in an eta unit; one eta lemma for every level (15 Dec 2026)

- **Status.** Proved in Lean (15 Dec 2026; standard axioms only; the curve theorems have no hypotheses). Task T012 (Gemini, pull request 29): `Level73/` (14 modules), `HeegnerDenom/EtaUnitPoly.lean`, `Check37bPoly.lean` and `Packaging.lean`; script `scripts/numerics/level73_check.py`.
- **Statement.**
  - **`strongBSD_curve73a1`**, **`strongBSD_curve73a2`** and **`strongBSD_isogenyClass_73a`**, with `Ш = 0` for both curves.
  - For 73a1 `= [1, −1, 0, 4, −3]`:
    - `X₀(73)` has genus 5, and the non-cuspidal poles of `φ` form a conjugate pair: `d = D(t)` with `D = t² + 15t + 64` (discriminant `−31`).
    - `T₀ = (3/4, −3/8)` has order 2, and `L/Ω = 1/2`.
    - `K = ℚ(√−2)`, with `y_K = ((1 + 3√−2)/2, (−2 + 3√−2)/4)`.
    - `Ш[2] = 0` by 2-descent.
  - 73a2 follows by the 2-isogeny transfer of 1.293.
  - General results:
    - **`FrickeBezout.ofEtaUnitPoly`**, for any `D ∈ ℚ[X]` with `IsCoprime D D*`.
    - The eta unit `t_N = (η/η_N)^{2d}` for every `N > 1`, where `(N − 1)/12 = n/d`: its divisor is `n((0) − (∞))`, and `t_N·(t_N ∘ w_N) = N^d`.
    - T011's constructor recovered (`frickeBezout37b_via_ofEtaUnitPoly`).
    - **`strongBSD_of_prime_level_denom`**: at prime `N`, take `Δ = −N^m` with `m` prime, torsion = Tamagawa = `m`, and `T₀ ≠ 0`. Certified data then gives strong BSD: the Hecke relations, traces, a bound on `L(f, 1)`, `y_K` and its saturation, and `Ш[p]` for `p | 2m`.
- **Checked (reviewer, PARI, 15 Dec 2026).**
  - 73a1: conductor 73, `c₇₃ = 2`, torsion 2, rank 0, `L/Ω = 1/2`, modular degree 3.
  - 73a2: `c = 1`, `Δ = 73`.
  - `T₀` has order 2, and `y_K` has infinite order over `ℚ(√−2)`.
  - The twist by `−8` has rank 1 and conductor 4672.
  - The capped build of the 17 modules exits 0, with peak 9.6 GB in one module (a note for promotion).
- **Classical link.** Gross–Zagier and Kolyvagin (recalled). As at 37b1, `y_K` is computed exactly, so Gross–Zagier is not used. The link named here: one Fricke–Bézout identity covers a conjugate pair of poles through a polynomial in the eta unit.
- **Open.**
  - 89b1 and 113a1, whose `T₀` has order 2, are within reach of the packaging theorem.
  - 67a1 and 109a1 by Hecke charts (T014; T012's report gives the numbers).
  - The packaging theorem's restriction to torsion = Tamagawa = `m` prime.

### 1.304 Böcherer sums factor through Gross's ternary lattices: `Λ²(I_i⁻¹I_j) ⊂ S_i ⊕ S_j` (15 Dec 2026)

- **Status.**
  - Exact computation: the mechanism for every pair at 389, and the identity in range at 37, 43, 53, 61 and 389.
  - *Update (15 Dec 2026):* proved in Lean for every `D` at 37, 43, 53 and 61, including the `ε` rule when `p² | D`. See 1.305.
  - Experiment E1, `scripts/numerics/bocherer389/` (`docs/RANK-AND-GENUS.md` §6).
- **Statement (observed).** Let `p` be a prime and `I_1, …, I_h` the left ideal classes of a maximal order of the
  quaternion algebra ramified at `p` and `∞`. Let `S_i` be Gross's ternary lattice of the right order of `I_i`.
  - The map `x ∧ y ↦ ((xȳ − yx̄)/n, (x̄y − ȳx)/n)` embeds `Λ²(I_i⁻¹I_j)` in `S_i ⊕ S_j` with cyclic quotient of
    order `2p`.
  - Under it the `Λ²` form is `W = (N + N′)/2`, and the Pfaffian is `(N − N′)/4p`.
  - The orbital Böcherer sums then satisfy `S_ij(D) = ε·Σ_{g² | D} σ₁(g)·Q_ij(|D|/g²)`, with `ε = 1/2`, or `1`
    when `p | D`.
  - At fundamental `D` prime to `p`: `S_ij(D) = ½·R_i(|D|)·R_j(|D|)`, a product of ternary representation numbers.
- **Geometric reading.**
  - A quaternary quadratic space has `SO(4) = (SL₂ × SL₂)/±1`, so its `Λ²` splits into self-dual and anti-self-dual
    halves. For `I_i⁻¹I_j` the halves are the trace-zero parts of the two orders it joins, the left order and the
    right order. This is the Hodge-star splitting behind the Klein duality of 1.253, now at the level of lattices.
  - A genus-2 sum is therefore a product of two weight-`3/2` sums. It vanishes when either factor does:
    - **by symmetry when the sign is `−1`:** `S_i` depends only on the `w`-orbit, and `φ` is odd under `w`. This is the
      Klein isometry of 1.253 at 37.
    - **by arithmetic when `L(f, 1) = 0` with sign `+1`:** at 389a1, Gross's form `Σ (φ_i/w_i)·θ_{S_i}` vanishes as
      a relation among 14 non-isometric ternary lattices.
- **Classical links (recalled).**
  - Böcherer–Schulze-Pillot: Fourier coefficients of Yoshida lifts as products of ternary representation numbers.
  - Gross (1987): the weight-`3/2` form is non-zero iff `L(f, 1) ≠ 0`, and its `D`-th coefficient squared is
    proportional to `L(f, 1)·L(f ⊗ χ_D, 1)`.
  - Waldspurger.
  - The links named here: the explicit index-`2p` embedding, and the reading of the two vanishing mechanisms as the
    two causes of `g_f = 0`.
- **Bearing on the paper's Question 3.** The genus-2 lattice sums see `L(f, 1)·L(f ⊗ χ_D, 1)` and no derivative. A
  quantity proportional to `L′(f, 1)·L(f ⊗ χ_D, 1)` has to leave the lattice side: Gross–Zagier heights, or the
  `p`-adic route of 1.302.
- **Open.**
  - A proof of the factorisation for every `D` and every prime level. It is explicit linear algebra on the embedding,
    within reach in Lean.
  - The `ε` rule when `p² | D`.
  - With Sturm's bound, a Lean proof of Gross's ternary relation at 389 would give the vanishing of every genus-2 sum
    there.

### 1.305 The ternary split in Lean: one gluing mechanism behind five corpus theorems (15 Dec 2026)

- **Status.** Proved in Lean (15 Dec 2026; standard axioms only).
  - `TernarySplit/`, 11 files, 5,699 lines. It was built by an agent and reviewed: a clean capped rebuild exits 0,
    with no warnings in the new files and a peak of 6.3 GB.
  - No existing file was edited.
  - Generators: `scripts/numerics/ternary_split/`. The level-37 gluing regenerates identically.
- **Statement.**
  - **The algebraic split** (`Algebra.lean`), in `ℍ[R, c₁, 0, c₃]` over any commutative ring:
    - `nrd(xȳ − yx̄) = nrd(x̄y − ȳx) = 4(nrd x·nrd y − ⟨x, y⟩²)`;
    - extended to `Λ²`, `N + N′ = 8·(Λ² Gram form)` and `N − N′ = 16c₁c₃·det·pf`;
    - so `N = N′` exactly when `pf = 0`, in both directions.
  - **Orbital sums as counts on the Klein quadric** (`FibreCount.lean`). The fibre of the Plücker map over a
    primitive point of the quadric has `σ₁(gcd)` elements, by Hermite's count through Tau Ceti's
    `FixedDetMatrices.ncard_reps`. So `S_G(−m) = Σ_{h² | m} h·#kleinShell(m/h²)`.
  - **Gluings** (`Count.lean`, `Glue.lean`). A `TernaryGlue` is an injective `ι : ℤ⁶ → ℤ³ ⊕ ℤ³`. Its image is cut
    out by one condition mod 2 and one mod `q`, so it has index `2q`, and the two forms are compatible. For any gluing:
    - `orbitalSum_eq`: `S_G(−m) = Σ_{h² | m} h·ε_q(m/h²)·R_{S₁}(m/h²)·R_{S₂}(m/h²)` for every `m`, with
      `ε = 1` if `q | m` and `1/2` otherwise;
    - `sum_sum_orbitalSum_eq`: `Σ a_i b_j S_{ij} = Σ_h h·ε·(Σ a_i R_{1i})(Σ b_j R_{2j})`, the
      Böcherer–Schulze-Pillot shape;
    - the vanishing principle: if either ternary combination vanishes, so does the genus-2 sum.
  - **Instances.**
    - At 37: four gluings (`Glue37.lean`), identified with the quaternion maps (`Glue37Quat.lean`).
    - At 43, 53 and 61: 8–10 gluings per level, with the corpus Gram matrices recomputed and checked.
- **Re-proved corpus theorems** (same statements):
  - `orbitalRepSum_gramC_eq_gramD` (37);
  - `orbitalBochererSum37a_eq_zero`. The Yoshida combination is `Σ h·ε·(R_{S(R₂)} − R_{S(R₃)})²`, and the two
    Gross lattices coincide;
  - `PrimeLevelDuality` at 43, 53 and 61 (`orbitalSum_eq_2_3`, `orbitalSum_eq_1_2`).

  The Klein isometry of 1.253 is the flip `(u, u′) ↦ (u, −u′)`. These proofs look alike because each lattice
  `I_i⁻¹I_j` glues to the pair of Gross lattices of the orders it joins, and the orbital sums see only that pair.
- **New theorems.**
  - `orbitalBochererSum37b_eq`: the 37b orbital sum is `½ Σ h·ε·(R_{SA} − R_{SC})(R_{SA} + 2R_{SC})`. The
    first factor is Gross's cusp-form combination and the second the Eisenstein (class-number) combination.
  - `orbitalBochererSum37b_eq_classNumber`: at fundamental `D` inert at 37, the 37b orbital sum is
    `ε·grossM(D)·h(ℚ(√D))`. This uses the corpus's `eichler_count_37_allD`.
  - `orbitalBochererSum37b_eq_zero_iff_L`: it vanishes iff `L(f_{37b} ⊗ χ_D, 1) = 0`. This uses the corpus's
    Gross formula `L_twist_cusp37b_one_eq_zero_iff`. It is the orbital form of Böcherer's conjecture for this
    combination.
- **Classical links (recalled).** Böcherer–Schulze-Pillot (Yoshida lifts), Gross 1987, Waldspurger, Eichler's
  embedding count, Hermite's `σ₁` count, and the `so(4) = so(3) ⊕ so(3)` splitting (cf. `S73/GenusTwoSplit` for
  `Sp(4) ≅ Spin(3,2)`). The link named here: the explicit gluing reduces the duality proofs at four levels to one
  statement about pairs of ternary lattices.
- **Open.**
  - At 389, and at every prime: done on 15 Dec 2026, task T016 (1.306, 1.307).
  - Tunnell's classes through the Hurwitz order are not an instance; see 1.307.
  - Whether `S73/GenusTwoSplit` and `AllGeneraUnification` are instances of the same lemma.

### 1.306 Gross's ternary relation for 389a1, and the vanishing of its genus-2 Böcherer sums (15 Dec 2026)

- **Status.** Proved in Lean (15 Dec 2026; standard axioms only; no hypotheses). Task T016, goal 1 (an agent,
  reviewed): `TernarySplit/Gross389*.lean` and `Level389*.lean`, 35 modules. A clean capped rebuild takes 6.5 minutes,
  exits 0 with no warnings, and peaks at 6.1 GB. Generators are in `scripts/numerics/ternary_split/`.
- **Statement.**
  - **`grossRelation389`**: Gross's ternary relation for 389a1, as an identity of `q`-series. Seven ternary theta
    series sum to seven others, among fourteen pairwise non-isometric lattices of determinant `4·389²`. In class form,
    `grossRelation389_classes`: `Σ_{i<33} (φ_i/w_i)·R_{S_i}(n) = 0` for every `n`.
  - **The route through weight 2** (`Gross389Weight2`, general in `S`):
    - `θ_{S ⊕ 1} = θ_S·θ₁` (`thetaZ_eq_mul`), where `S ⊕ ⟨1⟩` is an even quaternary form of level 3112;
    - `[SL₂(ℤ) : Γ₀(3112)] = 4680`, so Sturm's bound is 780;
    - ternary certificates to `q⁷⁸⁰`, then division by `θ₁` in `ℤ⟦q⟧`.
    No half-integral weight is needed.
  - **The vanishing** (`Level389Row0`, `Level389Bilinear`). With 33 gluings in row 0 and 253 gluings over the support
    of `φ`:
    - **`bocherer389_row`**: for every class `s` in the support and every `D < 0`,
      `Σ_t (φ_t/w_t)·S_{st}(D) = 0`;
    - **`bocherer389_ideals`**: the same for row 0 over all 33 classes;
    - **`bocherer389`**: the class-weighted sum of `f ⊗ f`, `Σ_{s,t} (φ_s/w_s)(φ_t/w_t)·S_{st}(D) = 0`.
  - **General packages** (`Gross389Vanishing`, any level):
    - `ternary_relation_of_sturm`;
    - `orbitalSum_eq_zero_of_sturm`, and its row and bilinear forms. If coefficients vanish up to Sturm's bound,
      every glued genus-2 sum vanishes.
  - `TernaryGlue.ofCert` builds a gluing from small matrix identities, and `TernaryGlue.swap` gives the transposed
    lattice.
- **What it shows.** At 37, 43, 53 and 61 the sign is `−1`, and the vanishing is a symmetry: `φ ∘ w = −φ`, so terms
  cancel in pairs. At 389 the sign is `+1` and the rank is 2. There `φ ∘ w = φ`, no terms cancel, and every genus-2
  sum vanishes because one ternary factor is Gross's relation, which holds because `L(389a1, 1) = 0` (Gross,
  recalled). Among the cases treated in the corpus, it is the first vanishing of this kind proved in Lean.
- **Checked in Python only.** That the 33 matrices are the Gross lattices of the right orders at 389, that the pair
  lattices are `I_i⁻¹I_j`, that the swap is conjugation, that `φ` spans the kernel of `B(2) + 2` (389a1), and the
  weights `w_i`. Brandt matrices are not in Lean.
  - **Update, 15 Dec 2026:** all of these are now proved in Lean (1.309).
- **Reviewer's checks (PARI, independent of the agent's code).**
  - The 33 determinants are `4·389²`.
  - `Σ (φ_i/w_i)·R_{S_i}(n) = 0` for `n ≤ 2000`.
  - There are 22 isometry classes, and 14 of them carry weight `±2`: seven `+2` and seven `−2`.
- **Classical links (recalled).** Gross (1987), Böcherer–Schulze-Pillot, Sturm.
- **Open.**
  - The statement over all `33 × 33` classes (561 gluings, mechanical with the generator).
  - Other prime conductors of rank 2.
  - Brandt matrices in Lean, which would make `φ` an eigenvector by proof rather than by script.

### 1.307 The ternary split at every prime, including 2 (15 Dec 2026)

- **Status.** Proved in Lean (15 Dec 2026; standard axioms only). Task T016, goal 2 (an agent, reviewed):
  `TernarySplit/General`, `GeneralCyclic`, `GeneralPlane`, `Pizer`, `PizerAux` and `Hurwitz`. A clean capped
  rebuild exits 0 with no warnings and peaks at 5.9 GB.
- **Statement.**
  - **`orbitalSum_eq_of_prime`**: for every prime `p` there are an even quaternary form `L` of level `p` and a
    ternary `S` with `det S = 4p²` such that `S_L(−m) = Σ_{h² | m} h·ε_p(m/h²)·R_S(m/h²)²` for every `m ≥ 1`. The
    witnesses are explicit:
    - Pizer's orders with `p` symbolic: `glue3` for `p ≡ 3 (mod 4)` and `glue5` for `p ≡ 5 (mod 8)`;
    - for `p ≡ 1 (mod 4)`, an auxiliary-prime order (`glueAux`), with the auxiliary prime found by Dirichlet's
      theorem and quadratic reciprocity from Mathlib (`exists_aux`);
    - the Hurwitz order at 2 (`glueH`).
  - **`QuatGlue`** reduces a gluing to quaternion identities (Gram, norms, the expansions of `uL` and `uR`, and
    `det S_i = 4q²`). Injectivity, the index `2q`, `κ = ±4q` and the bounds then follow. The index comes from
    `det_sq_of_form_sub` (`64·det(ι)²·det S₁·det S₂ = κ⁶`), without Sylvester–Franke.
  - **`CyclicGlue`** allows `q = 2`. At 2 the cokernel is `ℤ/4`, not `ℤ/2 × ℤ/2`, and the reduction is mod 8.
    `TernaryGlue.toCyclicGlue` makes every gluing at 37, 43, 53, 61 and 389 an instance.
  - The rule for `ε` is the same at every prime, 2 included: `1` when `p | m`, `1/2` otherwise.
- **Classical links (recalled).** Pizer (1980), Gross (1987), Böcherer–Schulze-Pillot, Eichler–Zagier, and
  `so(4) = so(3) ⊕ so(3)`.
- **Not an instance.**
  - Tunnell's gluing count (1.283) splits the order itself into two planes. This split takes `Λ²` into two
    3-spaces. What they share is the rule "one sign glues when `q ∤ m`, both when `q | m`".
    `GeneralPlane.uL_mul_add` proves that the plane of `x ∧ y` lies in Tunnell's `Hom(−u, u′)`.
  - `S73/GenusTwoSplit` decomposes the same Klein quadric as `ℤω ⊥ ω^⊥` (`sp(4) ≅ so(3,2)`). The only shared step is
    the discriminant–index identity.
- **Open.**
  - Maximality of the orders is not formalised. Proved: each lattice contains 1, is closed under multiplication, and
    has an even norm form of determinant `p²` and level `p`.
  - Ideals joining different maximal orders at an arbitrary prime: `QuatGlue` accepts them once their bases are
    given, but there is no uniform construction yet.
  - The field `QuatGlue.odd` is checked per instance, not derived.

### 1.308 Brandt traces and Ramanujan's `τ` read one vector of class numbers (15 Dec 2026)

- **Status.** Numerical cross-check (Python and PARI, exact arithmetic). Nothing in this entry is in Lean beyond what
  is cited. Script: `scripts/numerics/brandt_trace/brandt_trace_check.py`. It runs in 65 s under a 4 GB cap and makes
  11,545 exact checks. Its last line is `ALL BRANDT TRACE CHECKS PASSED`.
  - **Update, 16 Dec 2026:** the default levels now include 17, 73, 89 and 113 (`p ≡ 1 (mod 8)`, 1.312). There are
    16,654 checks, and all pass.
- **The vector.** For `m ≥ 1` and `t² ≤ 4m`, take the Hurwitz class numbers `H(4m − t²)`, and their refinement at a
  prime `p`:
  - `H_p(0) = (p − 1)/24`;
  - `H_p(D) = ½ Σ_f h′(−D/f²)·(1 − {−D/f² / p})` for `D > 0`.

  Here `h′ = 2h/w`, and the Eichler symbol `{d/p}` is `(d_K/p)` when `p` does not divide the conductor of `d`, and
  `1` when it does. Both are summed against `P_k(t, m) = (ρ^{k−1} − ρ̄^{k−1})/(ρ − ρ̄)`, where `ρ + ρ̄ = t` and
  `ρρ̄ = m`. `P_k(t, m)` is the character of `Sym^{k−2}` at an element of trace `t` and norm `m`.
- **The checks.**
  - **Level one, every `m < 60`:**
    - `Σ_t H(4m − t²) = 2σ(m) − λ(m)` (Kronecker–Hurwitz);
    - `Σ_t P₁₂(t, m)·H(4m − t²) = −2τ(m) − λ₁₁(m)` (Eichler–Selberg for `Δ`).

    Here `λ_j(m) = Σ_{d | m} min(d, m/d)^j`, and `λ = λ₁`. The corpus proves the second for primes in Lean
    (`Hub/TauTermByTerm`, `ramanujanTau_term_by_term`).
  - **Level `p`, for `p ∈ {11, 19, 37, 43, 53, 61, 67, 109, 389}`, every `m ≤ 100` prime to `p`, and
    `k ∈ {2, 4, 6, 8, 12}`.** Each trace is computed three ways:
    1. from the lattice vectors of the `h` maximal orders `O_i` built by `scripts/numerics/bocherer389/qalg.py`:
       `Σ_i Σ_{x ∈ O_i, nrd x = m} P_k(trd x, m)/|O_i^×|`;
    2. from class numbers: `Σ_t P_k(t, m)·H_p(4m − t²)`;
    3. from Hecke operators:
       - for `k = 2`, `σ(m) + tr T_m | S₂(Γ₀(p))`. For `k = 2` the first way is also `tr B(m)`, the trace of the
         Brandt matrix;
       - for `k ≥ 4`, `tr T_m | S_k^new(Γ₀(p))` (Jacquet–Langlands; PARI's `mftraceform`).

    All three agree.
  - **Weight 12 at level `p`:** `tr T_m | S₁₂(Γ₀(p)) = Σ_t P₁₂(t, m)·H_p(4m − t²) + 2τ(m)`. The old part of
    `S₁₂(Γ₀(p))` is spanned by `Δ(z)` and `Δ(pz)`.
- **What it shows.**
  - The weight-2 Brandt matrices behind 1.304–1.307, which also carry 389a1 at 389, and Ramanujan's `τ` are traces of
    one construction on one vector of class numbers.
  - The level is the local factor `1 − {d/p}`: whether `p` ramifies the order in the quaternion algebra, or not.
  - The weight is the polynomial `P_k`, the representation `Sym^{k−2}`.
  - In particular, `τ(m)` is half the gap between the full weight-12 trace at level `p` and its quaternionic part.
- **Classical links (recalled).** Kronecker and Hurwitz; Eichler's trace formula for Brandt matrices (Eichler 1955,
  1973) and its weight-`k` form (Hijikata; Pizer 1980, Gross 1987, Proposition 1.9); Eichler–Selberg; Jacquet and
  Langlands.
- **Open.**
  - In Lean, the class-number side of `tr B(m)` needs Eichler's count of optimal embeddings, `h(d)·(1 − {d/p})`
    summed over the classes, weighted by `1/|O_i^×|`. It is not in the corpus.
  - The Brandt matrices themselves are being formalised at 389 (branch `deep/brandt389`). If they land,
    `tr B(m) = Σ_t H_p(4m − t²)` at 389 is the weight-2 analogue of `ramanujanTau_term_by_term`, at a level where
    one eigenvalue is 389a1's.

### 1.309 The quaternion side of 389a1 in Lean: 33 maximal orders, Brandt matrices and Eichler's theta identity (15 Dec 2026)

- **Status.** Proved in Lean (15 Dec 2026; standard axioms only; no hypotheses). An agent did the work, and it was
  reviewed. There are 112 new modules in `TernarySplit/` (`Quat389*`, `Level389All*`, `Brandt389*`), and the
  generator is `scripts/numerics/ternary_split/gen_quat389.py`; 105 of the modules are generated and regenerate byte
  for byte. A clean rebuild of the 112 modules under a 12 GB cap exits 0 in 9 minutes, with no warnings and a peak of 6.7 GB; no module exceeds 6.7 GB on its own. This closes the items of 1.306 that were checked in Python only.
- **Statement.** The algebra is `B389 = ℍ[ℚ, −2, 0, −389]`, ramified at 389 and `∞` (`389 = 8·48 + 5`).
  - **Orders and ideals** (`Quat389Orders`).
    - `order389 i : Subring B389` for `i < 33`.
    - `O_0` is Pizer's order (`order389_zero_eq_pizer`).
    - The ideals `I_i` have left order `O_0` and right order `O_i`.
    - Gross's lattice of `O_i` is `S389_i`, and its norm form is `qnrd`.
    - `det S389_i = 4·389²`.
  - **All 561 pair lattices** (`Level389AllSpec`).
    - `latAll389 i j` is `I_i⁻¹I_j` with the form `2 nrd/n`. Its left order is `O_i` and its right order is `O_j`.
    - Its gluing `glueAll389 i j` is the `QuatGlue` of that lattice.
    - The 22 × 22 and row-0 tables of 1.306 are restrictions of these tables.
  - **Units and mass** (`Brandt389`).
    - `#O_i^× = 2w_i`.
    - `Σ_i 1/w_i = (389 − 1)/12`. This is the value of Eichler's mass formula, computed, not the formula.
  - **Brandt matrices.** `B(m)_ij = r_ij(2m)/(2w_j)`, the corpus convention, and `B(1) = 1`.
    - **`eichler389`**: for every class `i`, `Σ_j (φ_j/2w_j)·θ_{I_i⁻¹I_j} = φ_i·f` on `ℍ`, where `f = newform389` is
      the corpus's TauCeti newform of 389a1. The proof is a 55-term cusp form on `Γ₀(389)` and Sturm's bound.
    - **`brandt389_mulVec`**: `B(m)φ = a_m(f)·φ` for every `m`. In particular `B(2)φ = −2φ`, `B(3)φ = −2φ`,
      `B(5)φ = −3φ` and `B(7)φ = −5φ`.
    - **`brandt389_two_eigen`**: `B(2)v = −2v` if and only if `v ∈ ℚφ`. So 389a1 is the only form whose eigenvalue
      under `B(2)` is `a₂ = −2`.
  - **All 33 × 33 classes** (`Level389All`).
    - `bocherer389All_row`: for every row `i`, including those with `φ_i = 0`, and every `D < 0`,
      `Σ_j (φ_j/w_j)·S_ij(D) = 0`.
    - `bocherer389All`: the full `33 × 33` sum weighted by `(φ_i/w_i)(φ_j/w_j)` vanishes.
  - **Any prime level** (`Brandt389PrimeLevel`).
    - Sturm's bound on `Γ₀(N)`, for `N` prime.
    - `thetaRelationN`: a relation among theta series of level `N` with weights summing to 0, true below the bound,
      holds for every coefficient.
  - **Any algebra `ℍ[ℚ, c₁, 0, c₃]`** (`Quat389Basic`, `Quat389Lemmas`). These are generic despite the file names:
    `QuatGlue.ofZ` (gluings from integer certificates), the conjugate gluing, the left and right orders of
    `s·Ī·J`, and `#Oˣ` as a representation number.
- **What it shows.**
  - The vanishing of 1.306 is now the quaternion statement: Eichler's identity puts 389a1's newform on the 33 classes.
  - Gross's ternary relation then follows from `L(389a1, 1) = 0` by the route of 1.306, and the genus-2 sums vanish
    on all `33 × 33` classes.
  - What remains specific to 389 is data: the orders, the bases, and the theta tables to `q⁶⁵`.
- **Reviewer's checks (PARI, independent of the agent's code).** From the 561 bases `PM389_i_j` read out of the Lean
  files:
  - every normalised Gram matrix is even, of determinant `389²`;
  - `r_ii(2) = 2w_i`, the mass is `97/3`, and `B(1) = 1`;
  - row sums are `σ(m)` for `389 ∤ m`;
  - `B(m)φ = a_m(389a1)·φ` for every `m ≤ 200`, beyond the proved range of the theta tables, with `a_m` from
    `ellan`;
  - `ker(B(2) + 2) = ℚφ`;
  - `charpoly B(2) = (x − 3)·charpoly(T₂ | S₂(389))`;
  - `B(2)`, `B(3)` and `B(5)` commute, and `B(4) = B(2)² − 2`.

  The generator's 105 files regenerate byte for byte, after a fix to a duplicated header template (`f073c51`).
- **Classical links (recalled).** Brandt (1943) and Eichler (1955) for Brandt matrices and the theta identity;
  Pizer (1980); Gross (1987) for the eigenvector and the mass; Sturm (1987); Böcherer and Schulze-Pillot. The
  traces of these matrices are those of 1.308.
- **Open.**
  - **Completeness of the 33 classes.** Three pieces are missing:
    - Eichler's mass formula, which is not in Mathlib, TauCeti or the corpus;
    - the maximality of `O_0`;
    - the pairwise inequivalence of the classes, which is proved only in Brandt's form `B(1) = 1`.
  - **Uniformity in `p`.** The generic modules already work at any prime. What remains tied to 389 is the generator's
    names and the newform object.
  - **A full `BrandtSystem (Fin 33) ℕ` at 389:** done (1.310). It was in progress on 15 Dec 2026. The agent recorded this as needing
    Eisenstein and Hecke-algebra input. Review found each field reachable with tools already in hand:
    - **Row sums:** each row's theta series equals the Eisenstein series of `Γ₀(389)` (TauCeti's `E₂(z) − pE₂(pz)` at
      prime level), by Sturm, as `eis37_eq` does at 37.
    - **Detailed balance:** `I_i⁻¹I_j` and `I_j⁻¹I_i` are conjugate.
    - **Integer entries:** a unit of order 3 in `O₃₂` acts without fixed points.
    - **Commutation for all `m`, `n`:** `[B(2), B(m)] = 0` for every `m` by Sturm, and `B(2)` has a cyclic vector, so
      its commutant is commutative.

    Checked in PARI: the characteristic polynomial of `B(2)` is squarefree, with factors of degrees 1, 1, 2, 3, 6
    and 20; `e₃` is cyclic; 6 divides `r_{i,32}(2m)`; and `[B(2), B(m)] = 0` for `m ≤ 200`.

### 1.310 Brandt systems from theta series at any prime level: 389 and 61 (15 Dec 2026)

- **Status.** Proved in Lean (15 Dec 2026; standard axioms only; no hypotheses). An agent did the work, and it was
  reviewed. There are nine new modules in `TernarySplit/`: `BrandtCyclic`, `BrandtTheta`, `BrandtQuatUnits`,
  `BrandtTables`, `Brandt389System*` and `Brandt61System`. The generators are
  `scripts/numerics/ternary_split/gen_brandt_system.py N` and `gen_brandt_parity.py N`, and both regenerate their
  modules byte for byte. A clean rebuild under a 12 GB cap exits 0 in under 3 minutes, with no warnings after review fixes, and peaks at 6.1 GB.
- **Statement.**
  - **`ThetaBrandtData.toBrandtSystem`** (any prime `N`). The inputs are:
    - lattices `L_ij` of level `N` and weights `w_j`;
    - `r_ij = r_ji` and `2w_j ∣ r_ij(2m)`;
    - three finite checks to Sturm's bound: every row of `Θ = (θ_{L_ij}/2w_j)` against `−(1/24)(E₂(z) − NE₂(Nz))`
      (TauCeti's `correctedE2`); the symmetry of `B(m₀)·R(m)`, which is `[B(m₀), B(m)] = 0`; and a cyclic vector of
      `B(m₀)`.

    From these it builds a `CauchyDirichlet.BrandtSystem ι ℕ` for **every** `m`, with degree `σ₁⁽ᴺ⁾(m)`. It also
    proves that every `B(m)` is a polynomial in `B(m₀)`, and that `Σ 1/w_i = (N − 1)/12` (the constant term of one
    row).
  - **`commute_of_commute_of_cyclic`** (`BrandtCyclic`, any field). If `v` is a cyclic vector of `A`, any two
    matrices that commute with `A` commute with each other. It uses TauCeti's `exists_eq_sum_smul_of_commute`.
  - **`QuatGlue.card_units_dvd_rep`** (`BrandtQuatUnits`). The unit group of the right order acts freely on each
    shell, so its order divides `r(2m)` for `m ≠ 0`.
  - **Level 389: `brandtTheta389 : BrandtSystem (Fin 33) ℕ`.**
    - `brandtTheta389_B`: its matrices are `brandt389 m` (1.309) for `m ≠ 0`.
    - `brandtTheta389_deg`: the degree is `σ₁⁽³⁸⁹⁾(m)`.
    - `brandtTheta389_mass`: `Σ 1/w_i = 97/3`.
    - `brandtTheta389_mem_span`: every `B(m)` is a polynomial in `B(2)`.
    - Integer entries come from the six units of `O₃₂`. The cyclic vector is `e₃`, with its certificate taken mod 11.
  - **Level 61: `brandtTheta61 : BrandtSystem (Fin 5) ℕ`.** It is built from the corpus Gram matrices of
    `PrimeLevelDuality/Level61`. Since `61 ≡ 1 (mod 12)`, every `w_j = 1`, and integrality is the parity of the
    shells. The cyclic vector is `e₁`, taken mod 3.
- **What it shows.**
  - Commutation for every `m` needs no Hecke algebra. Sturm's bound gives `[B(2), B(m)] = 0` for every `m` from a
    finite check, and a cyclic vector makes the commutant of `B(2)` commutative.
  - Row sums need only the Eisenstein series of prime level.
  - So a Brandt system at a new prime level is data: theta tables, a cyclic vector and the units.
  - The corpus now has Brandt systems at 11, 32, 37, 61 and 389.
- **Reviewer's checks.**
  - PARI, independent of the agent's code: at 389, the characteristic polynomial of `B(2)` is squarefree, `e₃` is
    cyclic, `6 ∣ r_{i,32}(2m)`, and `[B(2), B(m)] = 0` for `m ≤ 200`. At 61, the matrix `brandtTheta61_B_two` has
    characteristic polynomial `(x − 3)·charpoly(T₂ | S₂(61))`, the same as `B(2)` from `qalg.py`'s orders.
  - The generators' five output modules regenerate byte for byte.
  - Review fixes (`d35649b`):
    - six lint warnings cleared;
    - the docstrings now call `Σ 1/w_i = (N − 1)/12` the mass of the listed classes, not Eichler's mass formula. It is
      the value of that formula, and the completeness of the list is not proved.
- **Classical links (recalled).** Brandt (1943); Eichler (1955); Pizer (1980); Gross (1987, §1–§2); Sturm (1987).
- **Open.**
  - **A new level with some `w_j > 1`** (for example 43 or 53) needs the quaternion modules of 1.309 at that level.
    `gen_quat389.py` is fixed to 389, though `qalg.py` handles every `p ≡ 3 (mod 4)` and `p ≡ 5 (mod 8)`.
    Generalising it is the next step.
  - **At 61**, the claim that the corpus matrices are the Gram matrices of `I_i⁻¹I_j` rests on a script. The Brandt
    system does not depend on it.
  - **The Hecke relations** `B(m)B(n) = Σ_{d ∣ (m, n), N ∤ d} d·B(mn/d²)` are not a field of `BrandtSystem`.
    - For each fixed `m` the relation is the modular-form identity `B(m)·Θ = T_m Θ`, with TauCeti's Hecke operators.
      It therefore follows from a finite check to Sturm's bound.
    - For all `m` at once it is Eichler's commutation relation, which is not proved.
  - **The completeness of the class list** (Eichler's mass formula proper).

### 1.311 Strong BSD for 67a1 and 109a1 through Hecke charts; strong BSD at prime level from per-prime chart data (15 Dec 2026)

- **Status.** Proved in Lean (15 Dec 2026; standard axioms only; no hypotheses). Task T014 was done by Gemini, pull
  request 30, and reviewed. There are 70 new modules: `HeegnerDenom/` (16), `Level67/` (25) and `Level109/` (28).
  The only change to an existing file adds 261 lines to `Kolyvagin/Main.lean` and removes nothing. Script:
  `scripts/numerics/hecke_charts_67_109.py`. A full capped build of the merged library (12 GB cap) exits 0. It rebuilt 406 modules in 28 minutes with a peak of 8.9 GB, and T014's folders have no warnings.
- **Statement.**
  - **`strongBSD_curve67a1`** (`67a1 = [0, 1, 1, −12, −21]`) and **`strongBSD_curve109a1`**
    (`109a1 = [1, −1, 0, −8, −7]`): `FormalConjectures.StrongBSD` with no hypotheses. The `_full` forms also give
    rank 0, `Ш = 0` and `BirchSwinnertonDyer`.
  - Each curve has `Δ = −N`, trivial torsion and `T₀ = O`, so no Fricke chart is available.
  - The Hecke chart at `ℓ = 2` comes from `a₂ = 2` at 67 and `a₂ = 1` at 109. The pole polynomials are Hilbert class
    polynomials: `D₁₀₉(j) = H₋₁₆(j)` and `D₆₇(j) = H₋₆₇(j)·H₋₂₈(j)`.
  - Modularity (`modularity_E67Q`, `modularity_E109Q`, for every `n`) comes from quaternary theta lattices and a
    Honda-type parametrisation relation (`HondaParam.frobeniusTrace_eq_of_rel`).
  - **General results:**
    - **`HeckeBezout.ofPolyJ`**: a Bézout certificate for `P(j)` against its Hecke resultant gives a chart at any
      prime `ℓ ∤ N`. **`PhiTwo`** proves the explicit `Φ₂` once for all levels.
    - **`(S3ₖ)`**: `RingClassHeegnerPointsMul`, Kolyvagin's axioms with a multiplier `k`, and `(k : 𝔽_p) ≠ 0` is
      enough. `(S3)` is the case `k = 1` (`ofOne`), and every earlier statement in `Main.lean` is unchanged.
    - **`SystemHecke`**: a Kolyvagin system in a Hecke chart at any prime level. Two charts whose `a_ℓ` are coprime
      cover every `p` (`exists_ringClassHeegnerPointsMul_of_two_hecke`).
    - **`BridgeOfA`**: when `T₀ = O`, the certificate `C` follows from `A` by Riemann's removable-singularity
      theorem.
    - **`HeckePackaging`**: `strongBSD_of_prime_level_chart_separation` gives strong BSD at a prime level from a
      Fricke or Hecke chart per prime. Its specialisation `strongBSD_of_prime_level_hecke_trivial_torsion` covers
      `Δ = −N` with trivial torsion.
- **What it shows.** With T012 (1.303), strong BSD at a prime level comes down to per-curve data:
  - modularity;
  - a chart for each prime: Fricke when `T₀ ≠ O`, Hecke otherwise;
  - the base Heegner point and its saturation;
  - `Ш[p]` for `p ∣ 2m`.

  Every general step is proved once. Task T017 applies this to the remaining prime conductors of rank 0 below 300.
- **Reviewer's checks.**
  - PARI, independent of Gemini's code. Both curves have conductor `N = |Δ|`, trivial torsion, Tamagawa number 1,
    analytic rank 0, `L/Ω = 1` and root number `+1`; `a₂ = 2` at 67 and `a₂ = 1` at 109. `polclass` gives
    `H₋₁₆ = x − 287496`, `H₋₆₇ = x + 147197952000` and `H₋₂₈ = x − 16581375`.
  - Gemini's script reruns under a 4 GB cap and prints `ALL T014 STAGE 0 EXACT CHECKS PASSED`.
  - Read in the diff: the change to `Main.lean` only adds lines, and `ofOne` gives back `(S3)`.
- **Links.**
  - Our Brandt systems (1.309, 1.310) are being generated at 67 and 109 (branch `deep/quat-any-prime`), next to
    Gemini's theta lattices there.
  - Heegner points reduce to supersingular points, so the chart data and the Brandt module meet through Gross's
    formula. That link is classical and is not formalised.

### 1.312 The Brandt module at any prime level, by generator: thirteen levels and their curves as eigenlines (15 Dec 2026)

- **Status.** Proved in Lean (15 Dec 2026; standard axioms only; no hypotheses). An agent did the work, and it was
  reviewed. There are 245 generated modules `TernarySplit/Q{p}*` at thirteen levels, plus three generic modules:
  `BrandtEigenline`, `BrandtCurveTrace` and `BrandtThetaCompare`. The generators are in `scripts/numerics/ternary_split/`:
  `gen_quat.py p`, `gen_brandt_system.py p --scheme q`, `gen_quat_eigen.py p` and `gen_quat_corpus.py p`. A new level
  takes four script runs and one build. `qalg.maximal_order` now covers `p ≡ 1 (mod 8)` with Pizer's auxiliary prime,
  matching `PizerAux.lean`. A clean rebuild of the 248 new modules under a 12 GB cap exits 0 in 9 minutes, with no warnings and a peak of 5.9 GB. All 198 headline theorems checked use only the standard axioms.
- **The levels.** 11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163 and 197. These cover Pizer's three cases
  (`p ≡ 3 (mod 4)`, `p ≡ 5 (mod 8)` and `p ≡ 1 (mod 8)`) and both residues of `p` mod 3, so every case of the unit
  groups (`w_j ∈ {1, 2, 3}`). No level is `≡ 7 (mod 8)`, which falls under the case `p ≡ 3 (mod 4)`.
- **Statement at each level `p`.**
  - The `h` maximal orders and ideals, with `O₀` equal to Pizer's order. At 17, 73, 89 and 113 that is the
    auxiliary-prime order.
  - Every lattice `I_i⁻¹I_j` is identified as a quaternion lattice, with its left and right orders.
  - `#O_i^× = 2w_i` and `Σ 2/#O_i^× = (p − 1)/12`.
  - `brandt{p} m` with `B(1) = 1`.
  - `brandtTheta{p} : BrandtSystem (Fin h) ℕ` for every `m`, through `ThetaBrandtData.toBrandtSystem` (1.310). At 113
    the cyclic vector is taken for `B(3)`, because `B(2)` has no cyclic basis vector there.
- **Eigenlines.** For each elliptic curve `E` of conductor `p` at these levels, and `φ_E = (w_j ψ_j)`:
  - `eigenline{p}_c`: `B(2)v = a₂(E)·v` if and only if `v ∈ ℚφ_E`. Here `a₂(E)` is defined by counting points mod 2
    (`BrandtCurveTrace`).
  - `B(m)φ_E = λ(m)·φ_E` for every `m`, from commutation. The theta series `Σ_j (φ_j/2w_j)θ_{L_ij} = φ_i·form` define
    a cusp form on `Γ₀(p)` whose coefficients are the `λ(m)`. `λ(ℓ) = a_ℓ(E)` is proved for primes `ℓ` up to Sturm's
    bound.
  - **Where the corpus has the newform** (11, 17, 19, 43, 53, 61, 73, and 67 and 109 from T014):
    - Eichler's identity `Σ_j (φ_j/2w_j)·θ_{L_ij} = φ_i·f`;
    - `B(m)φ_E = L(E)_m·φ_E` for every `m`, where `L(E)_m` is the `m`-th coefficient of `E.LFunction`;
    - `B(ℓ)φ_E = a_ℓ(E)·φ_E` for every prime `ℓ`.

    At 67 and 109 these are T014's curves, so the curves with strong BSD (1.311) are proved to be eigenlines of the
    Brandt module.
  - The corpus and T014 quaternary lattices at 17, 19, 43, 53, 61, 67, 73 and 109 (38 lattices) have the same theta
    series as the named `I_i⁻¹I_j`, by Sturm's bound (`BrandtThetaCompare`). PARI's `qfisom` finds them isometric,
    but that is not in Lean.
- **Uniform in `p`, proved once.**
  - `BrandtTheta`: from certificates to a Brandt system.
  - `BrandtEigenline`: a line certificate, commutation preserving the line, the eigenform, and Eichler's identity
    from coefficients up to Sturm's bound.
  - `BrandtCurveTrace`: `a_ℓ` by counting points.
  - `BrandtThetaCompare`.
  - `Pizer`, `PizerAux` and `General`.

  Per level, only split `decide +kernel` certificates remain: ideal products, theta tables to about `p/6`, and the row,
  commutation, cyclic and line checks. The number of pairs grows like `p²/288`. At 197 that is 153 pairs in 38 files.
- **Reviewer's checks.**
  - **PARI, independent of the agent's code**, reading the bases `PM{p}_i_j`, the weights and `ψ` out of the Lean files
    at all thirteen levels:
    - every normalised Gram matrix has determinant `p²`;
    - `r_ii(2) = 2w_i`, the mass is `(p − 1)/12`, `B(1) = 1`, and the row sums are `σ(m)`;
    - `charpoly B(2) = (x − 3)·charpoly(T₂ | S₂(p))`;
    - the number of eigenlines equals the number of rational newforms of level `p` (from `mfsplit`), two at 89;
    - `B(m)φ_E = a_m(E)·φ_E` for every `m ≤ 150`, with `a_m` from `ellan`;
    - `ker(B(2) − a₂)` is a line.
  - **The trace cross-check of 1.308**, rerun with the extended `qalg.py` at 17, 73, 89, 113, 163 and 197 (8,568
    checks). Lattice counts, the class-number traces `H_p(4m − t²)` and Hecke traces agree for weights 2 to 12. This
    supports the maximality and completeness of the new `p ≡ 1 (mod 8)` class lists, which Lean does not prove.
  - **Scripts.** All four generators reproduce the 106 modules of levels 43, 67, 89, 113 and 197 byte for byte.
    `e1_main.py` still prints `ALL E1 CHECKS PASSED`.
  - **A correction to the agent's report.** It gave 266 generated files; there are 245.
- **Classical links (recalled).** Brandt (1943), Eichler (1955), Pizer (1980), Gross (1987), Sturm (1987). The
  eigenline is Gross's vector `e_E` of the supersingular module.
- **Open.**
  - **Completeness and distinctness of the classes in Lean** (Eichler's mass formula, and the maximality of `O_i` for
    `i > 0`). The agent searched Mathlib, TauCeti, the corpus and `morley-smith-formal` and found none.
  - **Eichler's identity at 89, 113, 163 and 197.** The corpus has no newform at these levels. T017 builds the
    newforms at 89 and 113.
  - **Lattices with the same theta series that are not isometric** (PARI): two pairs at each of 61, 73 and 109. The Lean
    comparisons use only isometric pairs.

### 1.313 Strong BSD for the rank-0 classes of prime conductor below 300; the Neumann–Setzer family in `k`; weight-12 charts (T017, 16 Dec 2026)

- **Status.** Proved in Lean, by Gemini (T017, pull request 31), and reviewed. Standard axioms only; no hypotheses in
  the curve theorems. There are 425 new modules in `Level89/`, `Level113/`, `Level139/`, `Level179/`, `Level233/`,
  `NeumannSetzer/` and `HeegnerDenom/` (11 general modules), and a generator in `scripts/numerics/prime_level/`.
- **Curve theorems.** `FormalConjectures.StrongBSD`, with no hypotheses, for:
  - 89b1 `[1, 1, 0, 4, 5]` and 89b2 `[1, 1, 0, −1, 0]`;
  - 113a1 `[1, 1, 1, 3, −4]` and 113a2 `[1, 1, 1, −2, −2]`;
  - 233a1 `[1, 0, 1, 0, 11]` and 233a2 `[1, 0, 1, −5, 3]`;
  - 139a1 `[1, 1, 0, −3, −4]` and 179a1 `[0, 0, 1, −1, −1]`.

  Modularity is proved at all five levels (`modularity_E{N}Q`), and `Ш = 0` at 139 and 179. With T012 (73), T014 (67,
  109), T011 (37b) and the earlier 11, 17 and 19, **every isogeny class of rank 0 and prime conductor below 300** now
  has strong BSD in Lean with no hypotheses. That is twelve classes.
- **The Neumann–Setzer family, symbolic in `k`.** `N = (4k + 1)² + 64`, with `nsCurve1 k = [1, k, 0, 4, 4k + 1]`
  (`Δ = −N²`) and `nsCurve2 k = [1, k, 0, −1, 0]` (`Δ = N`).
  - Proved uniformly in `k`: the 2-isogeny; the 2-descent (`Ш[2] = 0` on both curves); torsion of order 2; the
    Tamagawa numbers `(2, 1)`; and the transfer `strongBSD_nsE2_of_nsE1`.
  - `strongBSD_neumannSetzer_family` takes the per-curve analytic data as hypotheses: the modular bridge, a Fricke
    chart, the Hecke and trace identities, and bounds on `L(f, 1)`.
  - It is instantiated at 89, 113 and 233 (and fits 73).
- **General modules.**
  - Weight-12 Fricke and Hecke Bézout charts against `η(τ)¹²η(Nτ)¹²`. These remove the high-weight Sturm certificates
    `M_A` and `M_C`.
  - `PrimeLevelBridge`, `CmIdealFourteen`, `ScaledIntegralDescent` and `HondaUnit`.
  - Zero-import kernels for theta enumeration (`FastThetaPure`) and truncated series arithmetic (`PolyTruncPure`). They
    keep `N = 233`, with a 7541-bit Bézout integer, under the memory cap.
- **Reviewer's checks.**
  - **Build.** The full library builds under a 12 GB cap: exit 0 in 74 minutes, peak 7.3 GB, no errors, and no
    warnings in the new folders. There is no `sorry`, `admit`, `axiom` or `native_decide`.
  - **Axioms.** 51 headline theorems were checked: every curve theorem and its `_full` form, modularity at five
    levels, the Ш theorems, the seven family theorems and the general chart constructors. All use exactly
    `[propext, Classical.choice, Quot.sound]`.
  - **PARI, independent of the generator.** All eight curves have conductor `N`, rank 0, root number +1 and analytic
    Ш equal to 1. The isogeny pairs have equal coefficients up to 1000. The family models are isomorphic to 73a1,
    89b1, 113a1 and 233a1 at `k = −1, 1, −2, 3`, and the discriminants are `−N²` and `N` symbolically.
  - **Script.** `stage0_check.py --all` passes in 57 s under 4 GB.
  - **Link to 1.312.** Gemini's newforms at 89 and 113 are signed sums of theta series whose signs are the Brandt
    eigenvectors `ψ89_0` and `−ψ113_0` of 1.312. 89b2 and 113a2 are exactly the generator's eigenline models.
- **Classical links (recalled).** Neumann (1971) and Setzer (1975) for the family. Kolyvagin; Gross–Zagier is not used.
  The Bézout identities are the T012/T014 chart method.
- **Next.** T018 (Gemini): one general theorem with decidable per-curve certificates, the sweep to 700, and 571a1,
  whose Ш has order 4.

### 1.314 Volumes: masses, class numbers, Tamagawa numbers and the BSD constants as one package; the Brandt self-pairing (16 Dec 2026)

- **Status.** A proposed structure (`docs/VOLUMES-PACKAGE.md`), with one numerical check. Nothing new in Lean.
- **Statement.** Five classical identities make these invariants one kind of object: a volume, or the constant term of
  an Eisenstein series.
  1. The quaternion mass is the constant term of the level-`p` Eisenstein series (Eichler; Siegel–Weil).
  2. Masses of genera are Tamagawa numbers times local densities (Weil). `τ(SL₁(B)) = 1` and `τ(SO(n)) = 2`.
  3. Hurwitz class numbers are the coefficients of Zagier's weight-3/2 Eisenstein series. Gauss's
     `r₃ = 12H(4n) − 24H(n)` is the one-class case.
  4. BSD is a Tamagawa-number statement (Bloch 1980; Bloch–Kato), and the `c_p` are its local volume factors.
  5. **The Brandt self-pairing.** For prime `N` and an optimal curve `E` of conductor `N`, with primitive Brandt
     eigenvector `ψ` and weights `w_j = #O_j^×/2`: `Σ_j w_j ψ_j² = deg(φ_E)·c_N(E)`. Together with Zagier's
     `deg φ_E = 4π²‖f‖²/vol(E)` and Rankin–Selberg, this links the supersingular weights, the modular degree, a BSD
     Tamagawa number, the Petersson norm and `L(Sym² f, 1)`.
- **Checked.** Identity 5 holds at all 14 eigenlines of the 13 generated levels, 11 to 197
  (`scripts/numerics/brandt_degree/brandt_degree_check.py`, integers only). `ψ` and `w` are read from the Lean modules,
  `deg` and `c_N` come from PARI, and the eigenvalues in Lean are checked to be the `a_ℓ` of the named optimal curve.
  For example, 11a1 gives `5 = 1·5`, 73a1 `6 = 3·2`, 89b1 `10 = 5·2` and 113a1 `12 = 6·2`.
  Source: Mestre (Katata 1986, Theorem 3.3(5), stated there without proof), with `c_N = ord_N(Δ_min) = #E(ℚ)_tors`
  for optimal curves of prime conductor (Mestre–Oesterlé 1989; Emerton 2003). Equivalently,
  `Σ_j w_j ψ_j² = deg(φ_E)·#E(ℚ)_tors`.
- **Interactions.**
  - The mass-formula agent (V1) proves identity 1.
  - Gross's formula at every prime level (V2) would give `L(E, 1)/Ω` from the Brandt module.
  - Identity 5 gives `c_N` and `deg φ_E` from the quaternion side, and it touches Wiles's numerical criterion through
    the congruence module `η` and `L(Ad f, 1)`.
- **Added the same day.**
  - Octonions, `G₂` and rank 16 (§4). The rank-16 mass is checked exactly:
    `691/277667181515243520000 = 1/|Aut(E₈ ⊕ E₈)| + 1/|Aut(D₁₆⁺)|`
    (`scripts/numerics/volumes/rank16_mass_check.py`).
  - The derivative floor (§5): Kudla's arithmetic Siegel–Weil formula as the setting for rank one.
  - Buildings and torsion (§6). The Brandt matrices are the adjacency operators of quotients of Bruhat–Tits trees, and
    the mass is an orbifold Euler characteristic. The discriminant of the degree-0 supersingular lattice is the order
    of the component group `num((p − 1)/12)` (Grothendieck, Mazur); this is checked at 13 levels
    (`scripts/numerics/volumes/component_group_check.py`).
- **Open.**
  - Ramanujan's `Δ` as the weight-12 column of the BSD dictionary (§7). Its period polynomials, computed exactly,
    reproduce the corpus's Lean relations `691 Λ(1) = 1620 Λ(3)` and `14 Λ(5) = 9 Λ(3)`, and give
    `Λ(2) : Λ(4) : Λ(6) = 48 : 25 : 20` (`scripts/numerics/volumes/delta_period_check.py`).
  - V1–V12 of `docs/VOLUMES-PACKAGE.md`.
  - The literature check (16 Dec 2026) found that theta lifts over `ℚ` do not reach weight one beyond the dihedral
    case. Langlands–Tunnell for octahedral images, and the modularity of semistable curves, are formalised in
    `anthropics/fermats-last-theorem` (a different Lean and Mathlib version). See `docs/VOLUMES-PACKAGE.md` §2.

### 1.315 Gross's formula at prime level: the Brandt eigenline gives `L(f, 1)·L(f ⊗ χ_D, 1)` (16 Dec 2026)

- **Status.** In Lean: `tau-track/TauTrack/GrossPrime/`, 56 files and about 16,500 lines, with the generator
  `scripts/numerics/gross_prime/gen_gross_prime.py`. Built from scratch under a 12 GB cap. The `#print axioms` of all
  1,874 theorems in the folder are subsets of `[propext, Classical.choice, Quot.sound]`.
- **Statement.** Let `N` be prime, `f` a normalised weight-2 newform on `Γ₀(N)` with rational coefficients, and `ψ` its
  Brandt eigenline (1.312) with weights `w_i`. Let `D < 0` be fundamental with `χ_D(N) = −1`, and let
  `e_i(D) = #{y : yᵀS_i y = |D|}` count vectors of Gross's ternary forms `S_i`. Then (`gross_formula`)

  `√|D|·L(f, 1)·L(f ⊗ χ_D, 1) = 2π²·⟨f, f⟩·(Σ_i ψ_i e_i(D))² / Σ_i w_i ψ_i²`,

  where `⟨f, f⟩ = ∫_{Γ₀(N)∖ℍ} |f|² dx dy`. The constant `2π²` does not depend on `N`.
  - **The generic theorem** takes Gross's Prop. 6.4 as a named hypothesis, `GrossProp64`: an identity of weight-2
    forms, `tr(Θ_K·V_N Θ_K) = heightForm`.
  - `grossProp64_of_sturm` reduces Prop. 6.4 to the coefficients below Sturm's bound.
    `grossProp64_neg_three`, `grossProp64_neg_four` and `grossProp64_of_primeDCheck` evaluate those coefficients for
    `D = −3`, `−4` and every prime discriminant `−q`, through genus theory and `B_{1,χ}` as a finite sum.
  - The other ingredients are proved: the Hecke–theta relation `T_ℓ θ_ij = Σ_k B(ℓ)_jk θ_ik` from a finite table,
    and the orthogonality of the height form to the Eisenstein line and to the other eigenlines.
- **Instances.** At eight levels (11, 17, 19, 67, 73, 89, 109 and 113) the formula holds unconditionally at 78 pairs
  `(N, D)`: `D = −3` and `−4` where small, and `D = −q` for `q ≡ 3 (mod 4)` up to 131 with `χ_D(N) = −1`.
  - Where `Σψ_i e_i(D) ≠ 0`, `central_values_ne_zero_{N}_{D}` gives `L(f, 1) ≠ 0` and `L(f ⊗ χ_D, 1) ≠ 0`. This is
    a second proof, from the quaternion side, of the `L(E, 1) ≠ 0` used by the rank-0 pipelines.
  - Where the sum vanishes, `twist_central_value_eq_zero_{N}_{D}` proves `L(f ⊗ χ_D, 1) = 0` exactly. The pairs
    are (11, −47), (11, −103), (19, −23), (19, −83), (67, −83), (67, −131), (109, −59) and (109, −67); PARI gives
    analytic rank 2 for each of these twists.
  - Agreement with the corpus's earlier formulas at 11 and 37b is proved in `Agree.lean`.
- **Checked.**
  - `gross_prime_check.py` makes 26,988 exact checks at 13 levels.
  - An independent float comparison (`scripts/numerics/gross_prime/gross_float_check.gp`, looked at, not asserted)
    uses PARI's `lfun` for both central values and `mfpetersson` for `⟨f, f⟩`. All 71 prime-discriminant instances
    agree to about `10⁻³⁷`, and the 8 vanishing twists have `|L| < 10⁻¹²`.
  - The two norms differ by a factor of the index: PARI's `mfpetersson` equals `⟨f, f⟩/(N + 1)`. This was
    calibrated at 11 against `4π²⟨f, f⟩ = deg φ·vol(E)`.
- **Interactions.**
  - **The denominator is 1.314(5).** `Σ_i w_i ψ_i² = deg φ_E·#E(ℚ)_tors`; the denominators in Lean are 5, 4, 3, 5,
    6, 10, 4 and 12. With `deg φ_E = 4π²⟨f, f⟩/vol(E)` (Zagier; Manin constant 1), the Petersson norm cancels:
    `√|D|·L(E, 1)·L(E^D, 1) = vol(E)·(Σψ_i e_i(D))²/(2·#E(ℚ)_tors)`. This is the shape of Gross's Prop. 11.2.
  - **V2 of `docs/VOLUMES-PACKAGE.md` is done** at these eight levels.
  - **The exact vanishings feed the rank-two investigation** (`docs/RANK-TWO.md`, 16 Dec 2026). Weak BSD for such a
    twist needs its sign, a lower bound for `L″`, and rank 2 by descent. The first target is `19a1 ⊗ χ₋₂₃`,
    `[0, 1, 1, −4937, 140415]` of conductor 10051, with points `(15, 264)` and `(61, 264)`. Weak BSD for 389a1 is
    already proved by another route (`BSDBridge.weakBSD_389a1`, from modular symbols).
- **Open.**
  - Prop. 6.4 uniformly in `N`. The eight level-dependent pieces are listed in the docstring of `HeightForm.lean`.
  - Composite `D` (genus theory with two or more primes) and `D = −8`.
  - Level 37, which has no TernarySplit data.
  - The derivative analogue (Gross–Zagier) is the subject of V9.
- **Credits.** Gross, *Heights and the special values of L-series* (1987), Props. 6.4, 8.3 and 11.2. Also Eichler,
  Gross–Zagier, Waldspurger, Pizer, Sturm, Gauss's genus theory and Dirichlet's class number formula.

### 1.316 Eichler's mass formula and complete class lists for `B_{p,∞}`, from a constant term (16 Dec 2026)

- **Status.** In Lean: `tau-track/TauTrack/MassFormula/`, 61 modules and about 33,700 lines, with the generators
  `MassFormula/gen_class_list.py` and `MassFormula/gen_complete.py`. Rebuilt from scratch by the reviewer, one capped
  build per heavy module, with 0 warnings. The `#print axioms` of all 3,057 theorems in the folder are exactly
  `[propext, Classical.choice, Quot.sound]`.
- **Statement.** Let `O` be the generated maximal order of `B_{p,∞}`. A left `O`-lattice is an `O`-stable lattice
  commensurable with `O`; classes are taken up to right multiplication by `B^×`; `unitCount` is `#O_R(I)^×`. For
  each `p ∈ {11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197}`, `complete{p}_unconditional` proves, with no
  hypotheses:

  `Nat.card (LeftClass O) = h  ∧  Σ_{[I]} 1/#O_R(I)^× = (p − 1)/24`.

  The class numbers are `h = 2, 2, 2, 4, 5, 5, 6, 6, 8, 9, 10, 14, 17`, as Eichler's class number formula gives
  (rechecked by the reviewer).
- **How.**
  - *The mass is a constant term* (`ConstantTerm.mass_eq_of_count`).
    `Σ_k θ_{L_k}/e_k + (1/24)(E₂(z) − N·E₂(Nz))` has no positive coefficients, so it is 0. Its constant term is
    `Σ 1/e_k − (N − 1)/24`. This is identity 1 of 1.314 in its simplest form.
  - *Completeness by Minkowski* (`classOf_surjective_minkowski`). Every class contains an integral ideal of index at
    most `8p/π²` (Mathlib's `exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure`). Below that bound, local
    counts of over-modules show that the generated list exhausts the classes:
    - no modules of odd exponent (`overModules_odd`);
    - at most `ℓ + 1`, `ℓ² + ℓ + 1` and `ℓ³ + ℓ² + ℓ + 1` at `ℓ²`, `ℓ⁴` and `ℓ⁶`;
    - multiplicativity across coprime indices.
  - *Uniform in `p`* (`ClassList.complete_of_primePow`): the same conclusion for any generated class list at any
    prime, given one named hypothesis. That hypothesis is the bound `σ(ℓ^a)` on the number of over-modules of index
    `ℓ^{2a} ≤ 8p/π²`. It is a true classical count: left ideals of reduced norm `ℓ^a` in `M₂(ℤ_ℓ)`.
- **Interactions.**
  - **The Brandt modules of 1.312 are now provably the whole supersingular module** at these thirteen levels. So the
    eigenlines of 1.312, Gross's formula (1.315) and the self-pairing 1.314(5) are statements about all of
    `Pic(O)`, not about a list.
  - This is V1 of `docs/VOLUMES-PACKAGE.md`.
  - The curve-side analogue `ModularCurve.sum_inv_placeWidth_eq_eichlerMass_of_ssPlaces` in
    `anthropics/fermats-last-theorem` is cited in a docstring and not used.
- **Update (16 Dec 2026): the local count is proved, and the uniform theorem has no hypothesis.**
  `ClassList.complete_unconditional` holds for every class list at every prime `p`. The class-list data includes
  the row-sum identity `Σ_j r(L_{0j}, m)/(2w_j) = σ_p(m)`, a statement about the listed lattices only.
  `Level{p}.complete{p}_uniform` re-derives the thirteen levels from it (`MassFormula/ResidueAlgebra.lean`,
  `LocalCountUniform.lean`, `UniformComplete.lean`, `UniformLevels.lean`; 91 theorems, standard axioms).
  - *Index `ℓ²`.* There are matrix units in `O/ℓO` for every `ℓ ≠ p`, including `ℓ = 2`:
    - the Gram matrix gives a perfect trace pairing mod `ℓ`;
    - Chevalley–Warning (`char_dvd_card_solutions`) gives an isotropic vector of the norm form mod `ℓ`;
    - a Peirce decomposition then gives `e, u, v` with `uv ≡ e` and `vu ≡ 1 − e`.

    Then `[K : L] = [L + eK : L]²`, and the over-modules of index `ℓ²` inject into the lines of a plane over
    `𝔽_ℓ`. There are `ℓ + 1` of these (`Projectivization.card_of_finrank_two`).
  - *Index `ℓ^{2a}`.* The descent `K ↦ O + ℓK` has steps of index `ℓ²` or `ℓ⁴`, so odd exponents do not occur. Each
    vertex has at most `ℓ` children outside `ℓ⁻¹O`, so the count is at most `σ(ℓ^a)`. These are the lattices of the
    Bruhat–Tits tree of `PGL₂(ℚ_ℓ)` (Serre, *Trees*).
  - *The two halves of completeness.* The theta shells of the listed classes (`row_sum`) show that the listed
    ideals of norm `m` already number `σ(m)`. The local count shows that no more exist. This is the
    shells-and-classes pattern of `Hub/LiouvilleTwelve.lean`, applied to ideals.
- **Open.**
  - New levels need only their generated class list with its row-sum identity; the local count no longer limits
    the level.
  - Siegel–Weil and the Tamagawa number beyond the identity of constant terms.
- **Credits.** Eichler (1938, 1955, 1958), Deuring (1950), Pizer (1980), Gross (1987, §1), Voight, *Quaternion
  Algebras*, chapters 17, 25, 41 and 42; Minkowski.

### 1.317 Weak BSD for `19a1 ⊗ χ₋₂₃`, a curve of rank two whose central zero comes from Gross's formula (16 Dec 2026)

- **Status.** In Lean: `tau-track/TauTrack/RankTwoTwist/`, 14 modules and about 4,550 lines, with exact scripts in
  `scripts/numerics/rank_two_twist/`. The reviewer rebuilt it from scratch, one capped build per module, with peak
  6.1 GB and 0 warnings. The `#print axioms` of all 341 theorems are subsets of
  `[propext, Classical.choice, Quot.sound]`. The scripts `descent_data.py` and `certificate.py` pass.
- **Statement.** `weakBSD_ETQ : FormalConjectures.WeakBSD ETQ.toAffine` holds, with no hypotheses, for
  `E : y² + y = x³ + x² − 4937x + 140415`. This is the quadratic twist of 19a1 by the character of `ℚ(√−23)`, of
  conductor `10051 = 19·23²`. Every continuation of `L(E, s)` vanishes to order exactly 2 at `s = 1`, and
  `E(ℚ) ≅ ℤ²`.
- **The chain.**
  1. *Coefficients.* `a_n(E) = χ₋₂₃(n)·a_n(19a1)` (`Twist.lean`). So `L(E, s) = L(f₁₉ ⊗ χ₋₂₃, s)`, and the
     modularity of 19a1 carries over.
  2. *The central zero from the quaternion side* (`Order.lean`): `L(E, 1) = 0` by
     `twist_central_value_eq_zero_19_m23` (1.315). The quaternion sum `Σψ_i e_i(−23)` vanishes at level 19, and
     `L(f₁₉, 1) ≠ 0`.
  3. *The sign* (`Fricke.lean`): `Λ(2 − s) = Λ(s)`, from the Fricke involution of the twist with `χ₋₂₃(−19) = 1`. So
     `L′(E, 1) = 0`.
  4. *`L″(E, 1) ≠ 0`* (`KCert.lean`, `SecondDeriv.lean`, `Coeffs.lean`, `Analytic.lean`). This uses the rapidly
     convergent series `L″(1) = 2x·Σ a_m K(mx)`, with `x = 2π/√10051`, and a certificate in exact rationals: 88
     coefficients and a margin of about 17. PARI gives `L″(E, 1) ≈ 6.50`.
  5. *Rank 2 by 2-descent* (`DescentModel`, `DescentPrimes`, `Descent19`, `Descent23`, `DescentRank`).
     - The model is `Y² = X³ − 92X² − 76176X + 11485648`: ShaTwo19's model scaled by 46, with the same cubic field
       (`Cubic76`).
     - Selmer classes are unramified outside `{2, 19, 23}`.
     - The local conditions are an even valuation at 19, and at 23 the three degree-one primes with a Hensel root
       `θ ≡ 19`. The unit `θ + 1 ≡ 20`, a non-square mod 23, fails the condition at 23.
     - These give `#Sel₂ ≤ 4`. The two points `(15, 264)` and `(61, 264)` give rank at least 2, so `#Sel₂ = 4`,
       the rank is 2, and `Ш[2] = 0` on the descent model.
  6. *Assembly* through `weakBSD_of_analyticOrderAt_eq_finrank`, as for 389a1.
- **Links to classical results.**
  - The classical proof that such a curve has analytic rank exactly 2 gets `L(E, 1) = 0` from the contrapositive of
    Kolyvagin's rank-zero theorem, or from modular symbols, which is the corpus's route at 389a1 (S52).
  - Here `L(E, 1) = 0` is Gross's formula read at a vanishing quaternion sum (Gross 1987). This is the known link
    between the vanishing of `L(f ⊗ χ_D, 1)` and the vanishing of the theta lift to the ternary forms.
  - The same chain applies to the other seven vanishing pairs of 1.315.
- **Open.**
  - ~~Transport `Ш[2] = 0` from the descent model to `ETQ`~~: done, `sha_torsionBy_two_ETQ` via `S56/ShaTransfer` (1.322).
  - ~~A generator for the seven other pairs~~: done, all seven (1.322).
  - Rank three, 5077a1, needs `L′ = 0` (`docs/RANK-TWO.md`, B1).
- **Credits.** Gross (1987); Birch and Swinnerton-Dyer; Buhler–Gross–Zagier (1985) for the derivative series;
  Cassels and Cremona for the descent. The corpus templates are `S51/Rank389*`, `BSDLadder/Rank389Mellin`,
  `TwistFamily/ShaTwo19` and `GenusOneBSD/Cubic76`.

### 1.318 The Eisenstein half and the cusp half: torsion as the congruence, Ш of twists from Gross's sums (16 Dec 2026)

- **Status.** Numerical (`docs/VOLUMES-PACKAGE.md` §8). The checks in `eisenstein_congruence_check.py` are exact; the
  table from `gross_sha_lookup.gp` rounds `Ш_an`.
- **Statement.**
  1. At each of the 14 Brandt eigenlines, `ψ` is congruent to the Eisenstein vector `(1/w_i)` exactly modulo
     `#E(ℚ)_tors`. That modulus divides `num((p − 1)/12)`, and `a_ℓ ≡ 1 + ℓ` modulo it. This is Mazur's Eisenstein
     ideal in the Brandt module.
  2. `Σ_i e_i(D)/w_i = 2h(D)/u_D` at all 71 pairs, and `Σ_i ψ_i e_i(D) ≡ c·2h(D)/u_D (mod #E(ℚ)_tors)`.
  3. `(s/2)² = Ш(E)c(E)·Ш(E^D)c(E^D)/(#E_tors·#E^D_tors²)` at all 63 pairs with `s ≠ 0`. It detects nine twists
     with `Ш_an = 9` and one with `Ш_an = 4`.
- **Interactions.**
  - The same picture holds at weight 12: the numerator 691 of `ζ(−11)` is Ramanujan's congruence prime and the
    numerator of the rank-16 mass (1.314).
  - Statement 3 is the Waldspurger–Gross mechanism behind Tunnell's theorem (1.285).
- **Open.**
  - Statement 1 in Lean. The congruence `w_iψ_i ≡ c` is a finite check per level, and `a_ℓ ≡ 1 + ℓ` follows from
    the rational torsion.
  - Statement 3 in Lean at one pair with `Ш_an = 9`, for example (11, −67). This needs strong BSD for the twist,
    which is of rank 0 with `Ш[3]` nontrivial.

### 1.319 Partition congruences as inertness in `ℤ[ρ]` and `ℤ[i]` (16 Dec 2026)

- **Status.** Numerical, with 21 exact checks (`docs/VOLUMES-PACKAGE.md` §9,
  `scripts/numerics/volumes/partition_lattice_check.py`). The mathematics is classical: Jacobi, Ramanujan
  (1919, 1921), Winquist (1969), Macdonald (1972), Serre (1985) and Ahlgren–Boylan (2003).
- **Statement.**
  - `Δ^{(ℓ²−1)/24} ≡ η(z)^{ℓ−1}η(ℓz)^{ℓ−1} (mod ℓ)`.
  - For `ℓ` = 5, 7 and 11, `η^{ℓ−1}` is the theta series of `ℤ[√−3]`, `ℤ[i]` and `ℤ[i]`, weighted by harmonic
    polynomials of degrees 1, 2 and 4 (36a1, `ψ²` of `E_i`, and Winquist/`B₂`).
  - `ℓ` is inert in each case. So `p(ℓn + β) ≡ 0 (mod ℓ)` is the divisibility of a lattice vector of norm `≡ 0`
    by `ℓ`.
- **Interactions.**
  - This is a second mechanism, beside the Eisenstein congruences of 1.318. The two overlap at 5 and 7, the
    exceptional primes of `Δ`. At 11 only the lattice mechanism applies, through `Δ ≡ f_{11a1} (mod 11)`.
  - `η(4z)⁶` is the cusp part of `L(H²(E_i×E_i))`, the central object.
- **Open.** The three congruences for all `n` in Lean. The route is the identities of item 2 (Jacobi is in S54;
  `η(4z)⁶` as a lattice sum is in S62), followed by inertness.

### 1.320 One picture: Hecke matrices, sums of squares, colored partitions (16 Dec 2026)

- **Status.** Numerical, mostly asserted (`docs/VOLUMES-PACKAGE.md` §10; scripts in `scripts/numerics/volumes/`:
  `brandt_matrix_hecke_check.py`, `sums_of_squares_split.gp`, `colored_partition_search.py` and
  `nonordinary_check.gp`). Classical throughout.
- **Statement.**
  1. The Brandt matrices recomputed from our Gram matrices satisfy the Hecke relations as matrix products at all 13
     levels. Their constant-vector eigenvalue is `σ`, and `charpoly B(ℓ) = (x − ℓ − 1)·charpoly T_ℓ`.
  2. `θ_{ℤ^k}` is a divisor-sum part plus a cusp part, congruent modulo `num((2^w − 1)B_w/w)` (`w = k/2` even)
     or modulo the Euler number `E_{w−1}` (`w` odd), for `k ≤ 32`. The cusp part is `(8/5)Σα⁴q^{Nα}` at
     `k = 10` and `16η(2z)¹²` at `k = 12`.
  3. All 540 colored-partition congruences mod primes `ℓ ≤ 61` are `T_ℓη^s ≡ 0 (mod ℓ)`. That is exact
     (CM by `ℤ[ρ]` or `ℤ[i]`, inert `ℓ`) in 537 cases, and only mod `ℓ` (non-ordinary, no CM) in three:
     `η(2z)¹²` at 19, `η(4z)¹⁸` at 23 and `η(12z)²²` at 61.
- **Interactions.**
  - This joins 1.318 (Eisenstein half, torsion as the congruence) and 1.319 (inert primes). The partition
    congruence mod 5 is the supersingular reduction of 36a1 at 5.
  - `η(2z)¹²` and `α⁴` on `ℤ[i]` appear on both the sums-of-squares and the partition side.
- **Open.**
  - Item 3 for all `ℓ`: the CM part is a theorem. The sporadic part is the question of which non-CM `η^s` are
    non-ordinary at `ℓ`.
  - In Lean: item 1 at one level for all `m` (the Brandt system modules already prove commutation, see
    `Q{p}SystemComm*`), and items 2 and 3 at one `k` and one `ℓ`.

### 1.321 Non-ordinary primes: Leech minus `E₈³`, `M₂₄` cycle shapes, Hida's balance, the mirror (16 Dec 2026)

- **Status.** Numerical, all asserted (`docs/VOLUMES-PACKAGE.md` §11; `nonordinary_leech_check.gp`,
  `nonordinary_mirror_search.py`). Classical ingredients: Mason, Ogg, Hida, Jochnowitz, Swinnerton-Dyer, Venkov.
- **Statement.**
  1. `τ = (r_{E₈³} − r_Λ)/720`. So `Δ` is non-ordinary at `ℓ ≥ 7` exactly when the Leech and `E₈³` shells of
     norm `2ℓ` agree mod `ℓ` (7 and 2411 for `ℓ ≤ 10⁵`). Equivalently `ℓ ∣ Σ_{E₈ shell 2ℓ}⟨r, x⟩⁸`.
  2. The non-ordinary primes 2, 3, 5, 7 of `Δ` are the `M₂₄` primes whose cycle-shape form `η(z)^aη(ℓz)^a` has
     weight `a ≥ 3`. The `M₂₄` primes 11 and 23 have weight 2 and 1 and are ordinary.
  3. `Σ_{4≤k≤ℓ+1} dim S_k(SL₂(ℤ)) = (g₀(ℓ) + g₁(ℓ))/2` (primes `5 ≤ ℓ ≤ 3000`). With Hida's periodicity, each
     non-ordinary level-one form of weight `≤ ℓ + 1` is one missing ordinary slot in weight 2 on `Γ₁(ℓ)`.
  4. Non-ordinary weights are palindromic, `k ↔ ℓ + 3 − k` with equal multiplicity, at all 27 primes `ℓ ≤ 600`
     that have any. Central gaps (`ℓ = 229, 257`) have multiplicity 2.
  5. All supersingular `j` lie in `𝔽_p` exactly for the Monster primes (`p ≤ 400`).
- **Interactions.**
  - 1.320, where the partition congruences are `T_ℓ ≡ 0` on `η^s`; 1.318 (Eisenstein congruences); our Brandt class
    numbers `h` (item 5).
  - The Leech congruence in Lean (`S47/LatticeCongruence`).
- **Open.**
  - A rule for 2411. None is expected: the image of `ρ̄_{Δ,2411}` contains `SL₂(𝔽₂₄₁₁)`, and the count fits the
    `1/ℓ` heuristic.
  - The multiplicity 2 at the centre of the palindrome (`ℓ ≡ 1 mod 4`): is it always 2?

### 1.322 Weak BSD and `Ш[2] = 0` for all eight rank-two twists of 1.315, from one rule (16 Dec 2026)

- **Status.** In Lean: `tau-track/TauTrack/RankTwoTwist/`, now 109 modules and about 30,500 lines, with exact
  scripts in `scripts/numerics/rank_two_twist/`.
  - The reviewer rebuilt all 109 modules from scratch, one capped build per module (12 GB cap).
  - The 24 headline theorems all depend on `[propext, Classical.choice, Quot.sound]` only.
  - The branch has no `sorry`, `axiom` or `native_decide`. The finite grid and table checks use `decide +kernel`.
  - The scripts `pair_data.py`, `level_numbers.py`, `descent_pairs.py`, `descent_data.py` and `certificate.py`
    pass. Independently, PARI confirms each curve's conductor, the twist identity `a_ℓ(E) = χ_D(ℓ)a_ℓ(E₀)` for
    `ℓ < 300`, `ellrank = [2, 2]`, analytic rank 2, trivial torsion and the regulator.
- **The rule.** `Rule.weakBSD_of_grossTwistCertificate` proves weak BSD once for any `GrossTwistCertificate`. The
  fields of a certificate are:
  - a newform `f` of prime level `N` with Fricke sign `+1`;
  - a fundamental `D` prime to `N` with `χ_D(−N) = 1`;
  - Gross's two outputs, `L(f, 1) ≠ 0` and `L(f, 1)·L(f ⊗ χ_D, 1) = 0`;
  - a curve `E` with `a_n(E) = χ_D(n)a_n(f)`;
  - the series certificate `Σ a_m K(mx) > 0` for `L″`;
  - `rank E(ℚ) = 2`.

  Birch's lemma for `f ⊗ χ_D` (`twistChiD_fricke`) gives the sign. `TwistRule.lean` proves `a_n(E^D) = χ_D(n)a_n(E₀)`
  for every `D = −q` with `q ≡ 3 (mod 4)` prime, given only local reduction data.
- **The eight curves.** Each has root number `+1`, trivial torsion and `c_q = 4`. Each gets `weakBSD_EQ` with no
  hypotheses, `Ш(E/ℚ)[2] = 0` on the curve itself (`sha_torsionBy_two_EQ`, carried from the descent model by
  `S56/ShaTransfer`), and `#Sel₂ = 4` on the descent model.

  | `(N, D)` | conductor | generators |
  |---|---|---|
  | (19, −23) | 10051 | (15, 264), (61, 264) |
  | (11, −47) | 24299 | (63, 1104), (110, 1104) |
  | (11, −103) | 116699 | (343, 5304), (3742, 228093) |
  | (19, −83) | 130891 | (−194, 3444), (469/4, 6885/8) |
  | (109, −59) | 379429 | (−44, 1762), (1726, 70497) |
  | (67, −83) | 461563 | (304, 3444), (−28, −3445) |
  | (109, −67) | 489301 | (218, 2135), (1024/9, 695/27) |
  | (67, −131) | 1149787 | (−306, 8580), (741/4, 17157/8) |

  The levels 11, 67 and 109 needed their own Gross data (`L11`, `L67`, `L109`, with `Tables/` extended to
  `M = 420` and `1050`). Each pair's 2-descent runs over the cubic field of its curve, unramified outside
  `{2, N, q}`.
- **Links to classical results.**
  - The vanishing `L(f ⊗ χ_D, 1) = 0` is Gross's formula at a vanishing quaternion sum (Gross 1987).
  - The derivative series is that of Buhler–Gross–Zagier (1985).
  - The descents are Cassels–Cremona.
  - Classically these curves would get analytic rank exactly 2 from Kolyvagin's contrapositive or from modular
    symbols. The rule replaces both by a quaternion sum, which is our Brandt matrix arithmetic (1.320).
- **Open.**
  - Strong BSD for the eight. Each has `#Ш_an = 1` to 38 digits (`docs/RANK-TWO.md` §2.1). This needs the
    regulator of the two generators against `L″(1)/2`, with a saturation proof at every prime up to the index bound.
  - Rank three (5077a1, B1).

### 1.323 Rank three from Heegner points, and the rule `ord = [N split] + 2·[t_D = 0]` for twist families (16 Dec 2026)

- **Status.** Numerical, asserted (`docs/RANK-THREE.md`; `scripts/numerics/rank_three/heegner_rank_three.gp`). The
  Lean route is §4 of that document. It needs the Gross–Zagier formula, which is not in the corpus (V9).
- **Statement.**
  1. In the twist families of 11a1, 17a1, 19a1, 37b1, 67a1 and 109a1, at 843 Heegner discriminants, `E^D` has
     analytic rank 3 exactly when the Heegner point `y_D = Σ φ(τ_Q)` is torsion. Otherwise the rank is 1.
  2. There are four rank-three twists: `37b1 ⊗ χ₋₁₃₉` (conductor 714877), `11a1 ⊗ χ₋₈₂₄`, `11a1 ⊗ χ₋₁₀₀₇` and
     `17a1 ⊗ χ₋₁₁₃₁`. Each has `ellrank = [3, 3]` and `#Ш_an = 1`.
  3. 5077a1: `y_D = 0` at all 38 Heegner `D ≥ −250`, and `L(E^{−7}, 1) ≠ 0`.
  4. Together with 1.315 and 1.322, for `f` of prime level, sign `+1` and `L(f, 1) ≠ 0`:
     `ord L(f ⊗ χ_D, 1) = [N splits in ℚ(√D)] + 2·[t_D = 0]`. Here `t_D` is Gross's quaternion sum `c_D` when `N` is
     inert, and `y_D` modulo torsion when `N` splits.
- **Interactions.**
  - 1.315 and 1.322 (the definite side).
  - 1.296 (rank-one certificates).
  - The Heegner systems of 11a1, 17a1 and 19a1, and T011 at 37b1.
  - `docs/V9-REPORT.md` (the indefinite side needs Gross–Zagier).
- **Links to classical results.** Waldspurger, Kohnen–Zagier and Gross 1987 on the definite side; Gross–Zagier 1986
  and Gross–Kohnen–Zagier 1987 on the indefinite side; both in one harmonic Maass form of weight 1/2 by Bruinier–Ono
  (Ann. of Math. 172 (2010)); Buhler–Gross–Zagier 1985 for 5077a1.
- **Open.**
  - The Gross–Zagier formula in Lean (T001, T002, and Néron local heights).
  - The rank-three rule as a Lean theorem with `y_D` torsion as a certificate field: done, 1.325.
  - Rank 4, which needs `L″ = 0` where `c_D = 0` (C3).

### 1.324 The corners of the modular triangle decide the twists by `−3` and `−4`; integers as area plus corners (16 Dec 2026)

- **Status.** Numerical, asserted (`docs/VOLUMES-PACKAGE.md` §12; `scripts/numerics/volumes/polyhedral_corners.py`).
  Classical ingredients: Klein (1884), Gauss–Bonnet, Eichler's mass formula, Gross (1987), Gross–Zagier (1986).
- **Statement.**
  1. The regular maps `{3, N}` are `X(N)`: the tetrahedron, octahedron and icosahedron for `N = 3, 4, 5`, the flat
     torus for 6, and Klein's quartic for 7. Euler's formula is the genus formula.
  2. For prime `p`: `g(X₀(p)) = (p + 1)/12 − ε₂/4 − ε₃/3`, and `h = (p − 1)/12 + ½[p ≡ 3 (4)] + ⅔[p ≡ 2 (3)] = g + 1`.
     In each case an integer is an area plus corner defects.
  3. The hexagonal (`D = −3`) and square (`D = −4`) corners decide the twists `E ⊗ χ_D`.
     - When `p` is inert, through the Brandt eigenvector at the class with `w = 3` or `w = 2`: `ψ_E(corner) = 0` iff
       `L(E, 1)L(E^D, 1) = 0` (12 cases).
     - When `p` splits, through the elliptic point of `X₀(p)`: `φ_E(corner)` is torsion iff
       `ord L(E) + ord L(E^D) ≥ 3` (58 cases, including 5077a1).
- **Interactions.**
  - 1.323: these are the cases `D = −3, −4` of the rule `ord = [p split] + 2[t_D = 0]`.
  - 1.319: the partition congruences are inertness in `ℤ[ρ]` and `ℤ[i]`; here splitting gives the corners.
  - 1.316: the mass formula.
  - 1.321: `E₈` and Leech.
- **Open.**
  - Inert side in Lean: Gross's formula at `D = −3` and `−4` is already proved (`GrossPrime/SmallD.grossProp64_neg_three`,
    `grossProp64_neg_four`, and `TernarySplit/Q{p}GrossSmall` at 11, 17, 19, 67, 89, 113). Open: the vanishing
    statements for the sign `−1` curves at 43, 53, 89, 163, 197.
  - Split side in Lean: 1.211 computes the `D = −4` point at the elliptic point `e₂ = (−6 + i)/37` of `X₀(37)` exactly
    (`Heegner/Level37.tendsto_XY37_e2`, giving `−2P`, of infinite order as predicted). Open: the torsion instances at
    389 (`D = −4`), 433, 229, 277.
  - The genus formula of `X₀(N)` as one Lean statement (TauCeti has Riemann–Hurwitz and the counts `ε₂`, `ε₃`), and
    `h = mass + ½[p ≡ 3 (4)] + ⅔[p ≡ 2 (3)]` at the 13 `MassFormula` levels.
- **Corrections (16 Dec).** The modular triangle `(2, 3, ∞)` has area `π/6`, and `SL₂(ℤ)∖ℍ` is two of them. The
  orders 24, 48, 120 belong to two different families of groups. The 24 of Eichler's mass is `−2/ζ(−1)`. All three
  are fixed in VOLUMES §12; no asserted integer changes.
- **The four curves sit on the corners** (VOLUMES §12.7). `T(E_i × E_i) = ⟨2⟩²`, which is `ℤ[i]` with `2|z|²`, and
  `T(E_ρ × E_ρ) = A₂`, which is `ℤ[ρ]` with `2|z|²` (Shioda–Mitani; NS determinants `−4`, `−3`, asserted). The map
  of the corpus is `docs/CORNERS-MAP.md`.
- **Addendum: `j`.** `j(ρ) = 0` and `j(i) = 1728`, and `j = θ_{E₈}³/Δ`. Folding `X₀(p)` by `w_p` gives
  genus 0 exactly at the 15 primes dividing `|M|` (Ogg), a count of area plus corners in which the fixed points of
  `w_p` are CM points of discriminant `−4p` and `−p`. Singular moduli factor over primes inert in both CM fields
  (Gross–Zagier 1985). VOLUMES §12.6.

### 1.325 The rank-three rule in Lean, with Gross–Zagier as a named hypothesis; `37b1 ⊗ χ₋₁₃₉` (16 Dec 2026)

- **Status.** Lean, standard axioms only (`tau-track/TauTrack/RankThree/`; `docs/RANK-THREE.md` §5).
  Gross–Zagier is a hypothesis (`GrossZagier B`), stated for a period bridge and true by Gross–Zagier 1986 and
  Yuan–Zhang–Zhang 2013.
- **Statement.**
  - For a newform `f` of sign `−1`: `L(f, 1) = L″(f, 1) = 0` and `L‴(f, 1) = 2x·Σ aₘ K₃(m x)`, with
    `K₃(y) = ∫₁^∞ log³t·e^{−yt} dt`. A positive certified series gives `ord = 3`.
  - `weakBSD_of_heegnerTwistCertificate`: from `L(f, 1) ≠ 0`, a Heegner system whose trace has finite order, the
    `K₃` certificate and `rank = 3`, with `GrossZagier`, weak BSD holds for `f ⊗ χ_D`.
- **Instance.** `E = 37b1 ⊗ χ₋₁₃₉`, of conductor `714877`.
  - Proved: the twist identity, `L‴ > 0` (certified bound `7422`), `rank ≥ 3`, the Heegner system of class number 3,
    and `L(37b1, 1) ≠ 0`.
  - Open: `rank ≤ 3` (2-descent over the cubic field of discriminant 148), the trace having finite order (exact
    Heegner points over the cubic Hilbert class field), and `GrossZagier bridge37b`.
- **Interactions.**
  - 1.322: the rank-two rule, which has the same shape with Gross's formula in place of Gross–Zagier.
  - 1.323: the numerics.
  - 1.324: the corners `D = −3, −4`.
  - T020, T002, T001: the Gross–Zagier programme.

### 1.326 Strong BSD from a prime-level certificate; `353a1` and `353a2` (T018, 16 Dec 2026)

- **Status.** Lean, standard axioms only (`tau-track/TauTrack/PrimeLevel/`, 22 modules; `TauTrack/Level353/`,
  294 modules). Reviewed by a clean rebuild of all 316 modules (no failures or warnings, peak 6.6 GB), `#print axioms`
  on the general theorem and all instances, and PARI.
- **Statement.**
  - `strongBSD_of_primeLevelCertificate`: for an elliptic curve `E` of odd prime conductor `N` with sign `+1`, a
    `PrimeLevelCertificate` gives strong BSD. Its fields are all checkable data:
    - a minimal integral model with `|Δ| = N^k`, its split node mod `N`, the Tamagawa product and torsion;
    - the exact value `L(f, 1) = Ω·n·∏c/tors²` for a natural number `n`;
    - modularity through a period bridge with denominator and the Fricke relation;
    - a class-number-one Heegner field with the Kolyvagin pole-separation witnesses at every prime outside a finite
      set;
    - a descent specification for `Ш` at that finite set.

    The theorem proves `#Ш = n`.
  - Instances: `353a1 = [1, 1, 1, −2, 16]` directly, and `353a2 = [1, 1, 1, −7, 4]` across the 2-isogeny. `73a1`,
    `109a1` and `113a1` are re-derived through the certificate.
- **Open.**
  - The other 12 rank-0 classes of prime conductor `300 < N < 700`. Eleven are registered in the generator and need
    only generating and building.
  - `557a1` needs the primitive determinant-4 Hecke chart.
  - `571a1` (`#Ш = 4`) needs `Ш[4] = Ш[2]`, through the Cassels–Tate pairing or a second 2-descent.
  - Report in `tasks/done/T018-prime-level-rule.md` §6.
- **Interactions.**
  - T017 (the twelve classes below 300).
  - 1.293 (ten curves of conductor 11, 17, 19).
  - 1.325 (the rank-three rule, which needs Gross–Zagier where this needs only Kolyvagin at rank 0).

### 1.327 Equilibrium, fluctuations, shapes and torsion at prime level: the curves as modes of a partition function (16 Dec 2026)

- **Status.** Numerical, exact and asserted (`docs/CORNERS-PROGRAMME.md`;
  `scripts/numerics/corners/equilibrium/partition_function.py`). Classical: Eichler's mass and trace formulas,
  Siegel–Weil, the Jacquet–Langlands correspondence, Mazur (1977), Gross (1987).
- **Statement.** At prime level `p`, with the classes of maximal orders as configurations weighted by `1/w_i`:
  1. **Equilibrium.** The weighted average of the theta series is the Eisenstein series:
     `Σ θ_ij/(w_i w_j) = M²(1 + 24/(p − 1)·Σ σ_p(m)qᵐ)`, with `M = (p − 1)/12` (13 levels, to `q^120`).
  2. **Fluctuations.** The cusp eigenvectors have mass-weighted mean 0, one mode per isogeny class.
  3. **Shapes.** Eichler's trace formula: `tr B(m) = (p − 1)/12·[m = □] + ½ Σ_{s² < 4m} H_p(4m − s²)`. Here `H_p`
     counts CM shapes weighted by `1/|Aut|`, with `½` and `⅓` at the corners, through orders of conductor prime to
     `p`. Checked by 1527 identities from the Brandt data, and by 3013 identities `Σ_E a_m(E) = shapes − σ(m)` from
     PARI for every `p < 400`.
  4. **Torsion.**
     - Mazur's Eisenstein congruences hold at every prime dividing `num((p − 1)/12)`, for all `p < 600`.
     - `#E(ℚ)_tors | num((N − 1)/12)` for 87 curves of prime conductor.
     - `ψ_E` is congruent to a constant vector modulo exactly `#E(ℚ)_tors` (13 curves).
- **Interactions.**
  - 1.318, now with "exactly".
  - 1.324: the corners are the weights `½` and `⅓`.
  - 1.251: §5 of the programme states in what sense the lattice side and Tate's BSD compute the same number.
  - 1.316: the mass formula.
- **Open (Lean).**
  - Eichler's trace formula per level and `m`, from TauCeti's `hurwitzClassNumber` and `TernarySplit/`.
  - The exact torsion congruence per curve.

### 1.328 The configurations as Voronoi polytopes: equal volume, kissing number = symmetry, the mirror and the root number (16 Dec 2026)

- **Status.** Numerical, exact and asserted at the 13 TernarySplit levels and at the Hurwitz order
  (`docs/CORNERS-PROGRAMME.md` §8; `scripts/numerics/corners/equilibrium/voronoi_configurations.py`). Classical:
  Voronoi (1908), Eichler, Deuring, Eichler–Shimura, Gross (1987), Ogg (1974).
- **Statement.** For the maximal orders `O_i` at prime level `p`, with the trace form:
  1. **Equal volume.** `det = p²` for every `i`.
  2. **Kissing number.** `kiss(O_i) = |O_i^×| ∈ {2, 4, 6}`, and `Σ 1/kiss = (p − 1)/24`. The Hurwitz order is the
     24-cell with `|Aut| = 1152`.
  3. **Symmetry groups.** `|Aut(O_i)| ∈ {|O_i^×|², 2|O_i^×|²}`. The doubled cells number `ν/2`, the `𝔽_p`-rational
     supersingular `j`, and `genus(X₀(p)⁺) = (h − #doubled)/2`.
  4. **The mirror.** The undoubled cells pair off by isometry. The pairing commutes with the Brandt matrices, and `ψ_E`
     has mirror parity equal to the root number of `E` (14 curves). The odd modes vanish on all doubled cells,
     corners included.
- **Interactions.**
  - 1.324: the corner vanishing for sign `−1` is this parity; Ogg's primes are where every cell is doubled.
  - 1.327: the ensemble and its modes.
  - 1.322 and 1.325: the rank rule, with parity from the mirror.
- **Open (Lean).** The isometry pairing and the parity statement per level, from the TernarySplit Gram matrices and
  Brandt data. Also the general statement that the Frobenius involution on the Brandt module is `U_p`.

### 1.329 The configurations at every place: the mirror is `B(p)`, and each `ℓ`-isogeny graph is Ramanujan (16 Dec 2026)

- **Status.** Numerical, exact and asserted at the 13 TernarySplit levels
  (`scripts/numerics/corners/equilibrium/voronoi_configurations.py`, parts 7 and 8; `docs/CORNERS-PROGRAMME.md` §9;
  `docs/CORNERS-KEY-FACTS.md` K13 and K14).
- **Classical.** Gross 1987, §2; Pizer 1990; Eichler–Shimura; Hasse; Kesten 1959; Serre, *Trees*.
- **Statement.**
  1. **The mirror is the Hecke operator at the ramified prime.**
     - The Brandt matrix `B(p)` is the permutation matrix of the isometry pairing of 1.328.
     - So the mirror parity of `ψ_E` is `a_p(E)`, which at prime level is the root number.
  2. **Each other prime is a tree.** For each prime `ℓ ≠ p` with `ℓ ≤ 13`:
     - `B(ℓ)` has non-negative integer entries, row sums `ℓ + 1`, and is self-adjoint for the weights `1/w`. It is the
       `ℓ`-isogeny graph, a finite quotient of the `(ℓ + 1)`-regular tree.
     - Every eigenvalue other than `ℓ + 1` satisfies `λ² ≤ 4ℓ`, proved exactly by Sturm sequences on the squarefree
       characteristic polynomial and on its resultant with `y − x²`.
- **Reading.** The owner's "tiling different levels of infinity" corresponds to the places of `ℚ`. Each place has a
  space with its own boundary at infinity:
  - `ℍ` and the cusps at `∞`;
  - the tree and `P¹(ℚ_ℓ)` at each `ℓ ≠ p`;
  - the mirror at `p`;
  - the compact `ℍ_Hamilton` with the finite groups `O_i^×` at `∞` on `B`.

  The configurations tile each of these. The corner weights `½` and `⅓` recur at every place. In the tower
  `(2, 3, N)`, the corner lattices `ℤ[ρ]` and `ℤ[i]` are the flat tilings, `{3, 6}` and `{4, 4}`, between the
  spherical (Platonic) and the hyperbolic ones.
- **Interactions.**
  - 1.328: the mirror.
  - 1.327: the modes, whose eigenvalues are the vibrations of every tree at once.
  - 1.324: the corners.
  - Mazur and Ogg: the two cusps carry the torsion (CORNERS-PROGRAMME §9).
- **Open (Lean).** Task T021: per level, `B(p)` = the mirror, the parity, and the Ramanujan property as a Sturm
  certificate. In general, `B(p)` as the Frobenius involution.

### 1.330 The four curves at the corners in Lean; Shioda–Mitani; self-products carry `Q²` (16 Dec 2026, lane `deep/corners-fourcurves`)

- **Status.** Lean, 431 theorems, all printing only the standard axioms (checked by a meta-program over the modules
  `TauTrack/Corners/FourCurves/*`). Clean rebuild of the 7 modules. Script
  `scripts/numerics/corners/fourcurves/fourcurves.py` passes. Report: `docs/CORNERS-FOURCURVES.md`.
- **Statement.**
  1. **The lattice.**
     - `H² = Λ²ℤ⁴` is even unimodular of signature `(3, 3)`, and `x·x = −2 Pf(x)` is the Klein quadric
       (`H2_even_unimodular_signature`, `inter_kleinToLatticeEquiv`).
  2. **The four curves at a principal CM point.**
     - For `τ² + bτ + c = 0`, the classes `E × 0`, `0 × E`, `Δ` and `Γ_τ` span `NS(E_τ × E_τ)` over `ℤ`
       (`integralHodgeConjectureFor_principal`). The Gram determinant is `b² − 4c`.
     - The transcendental lattice has Gram `[[2, b], [b, 2c]]`.
     - Gluing: `NS^∨/NS ≅ T^∨/T`, of order `|D|`.
  3. **The corners** (`fourCurves_at_corners`).
     - The determinants are `−4` and `−3`, with `T = ⟨2⟩² ≅ (ℤ[i], 2N)` and `T = A₂ ≅ (ℤ[ρ], 2N)`.
     - The integral Hodge conjecture for `E_ρ × E_ρ` holds by explicit cycles (`integralHodgeConjectureFor_ERhoERho`,
       new; S43 had `E_i × E_i`).
  4. **What is special to the corners.**
     - `Stab(z) ≅ Aut(E_z)` (`stabilizerEquivAut`).
     - The fourth curve is the graph of an automorphism (degree 1) exactly when `D ∈ {−3, −4}`
       (`exists_aut_graph_basis_iff`), that is, at the orbits of `i` and `ρ` (`orbit_corner_iff`).
     - At every CM point the rank of `NS` is 4. What singles out the corners is the degree of the fourth curve.
  5. **Shioda–Mitani (1974)** (`shiodaMitani`).
     - For `E_τ × E_{aτ+b}` with `b² < 4ac`, `T` has Gram `2[a, b, c]` and glue index `|D|`.
     - For self-products `E_τ × E_τ`, `T ≅ 2·Q²`, the Dirichlet composition square (`selfProduct`). This is
       isometric to `2Q` exactly when `[Q]³ = 1`. The first failure is `D = −15`; the one formalised is
       `D = −20` (`not_isometric_twenty`).
- **Corrections carried into the corpus.**
  - The automorphism `ρ` of `E_ρ` has order 3, and the order-6 generator is `1 + ρ = −ρ²`.
  - "T = 2Q" holds for `E_τ × E_{aτ+b}`, not for self-products.
- **Open.**
  - The `Q²` law for every primitive `Q`.
  - The discriminant quadratic forms `q_NS = −q_T`; only the groups are done.
  - The NS signature `(1, 3)`.
  - The classification half of Shioda–Mitani, and the Shioda–Inose K3.
- **Interactions.** 1.324 and VOLUMES §12.7 (the corner lattices); S43; S67 (`Zeta12`); the four-curves key fact.

### 1.331 Integers from the triangle in Lean: genus as area minus corners, class number as mass plus corners, Klein's Platonic levels (16 Dec 2026, lane `deep/corners-integers`)

- **Status.** Lean, 219 theorems, all printing only the standard axioms (meta-program over
  `TauTrack/Corners/Integers/*`). Clean rebuild of the 5 modules. Script
  `scripts/numerics/corners/integers/corner_integers.py` passes. Report: `docs/CORNERS-INTEGERS.md`.
- **Build note.** The modules import about 370 TauCeti modules that are not yet built in the shared package
  directory: the closure of `CongruenceSubgroups.Genus`, plus `TriangleGroup.Polyhedral` and the `SL₂`/`PSL₂`
  cardinality files. The review built them against a private copy of TauCeti, using `lake --packages`.
- **Statement.**
  1. **Gauss–Bonnet for every finite-index `H ≤ SL₂(ℤ)`.**
     - The area of `X(H)` is `2d·π/6`.
     - `12g + 3ε₂ + 4ε₃ + 6ε∞ = 12 + d` (`twelve_mul_genus_add_corners`). This is independent of TauCeti's
       Riemann–Hurwitz route, and agrees with it.
  2. **Prime level** (`genus_X0_prime`).
     - `g(X₀(p)) = (p + 1)/12 − (1 + χ₄(p))/4 − (1 + (p/3))/3` for every prime `p`.
     - Genus 0 exactly at `{2, 3, 5, 7, 13}` and genus 1 exactly at `{11, 17, 19}`.
  3. **Class number = mass + corner defects, for every class list.**
     - `h = (p − 1)/12 + Σ(1 − 1/w_i)` (`ClassList.card_leftClass_eq_mass_add_defect`).
     - At the 13 levels (`corners11` … `corners197`): the corner counts, and `h = g + 1`.
  4. **Klein.**
     - `Δ(2, 3, N) ≃* PSL₂(ℤ/N)`, which is `A₄`, `S₄`, `A₅` for `N = 3, 4, 5`.
     - The regular maps `(V, E, F, g)` for `N = 3, …, 7`, including the torus `{3, 6}` at `N = 6` and Klein's quartic
       at 7.
     - `PSL₂(𝔽₇)` is a quotient of `Δ(2, 3, 7)`.
     - The 24 Hurwitz units are `≃* SL₂(𝔽₃)`, and modulo the centre `≃* A₄`.
  5. **Valence.** `k = 4a + 6b + 12·ord_∞` (cites TauCeti's `valence_formula_weighted`).
- **Correction carried into the corpus.** TauCeti has the assembled genus formula (`CongruenceSubgroups/Genus.lean`).
  CORNERS-MAP F4 has been corrected.
- **Open.**
  - Uniform corner counts for every class list (`#{w = 2} = [p ≡ 3 (4)]`, `#{w = 3} = [p ≡ 2 (3)]`). These need
    Eichler's embedding numbers over a general `ClassList`; the congruences mod 2 and mod 3 are proved.
  - `dim S₂(Γ₀(p)) = g` beyond `p = 11`.
  - The orbit form of `E` and `F`.
  - `PSL₂(𝔽₇)` as the full automorphism group of `X(7)`.
- **Interactions.** 1.324 (now Lean at its integer layer); VOLUMES §12; CORNERS-KEY-FACTS K1–K3.
