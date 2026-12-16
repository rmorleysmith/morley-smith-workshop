# Kohnen–Zagier beyond dimension one

Level one, weight `2k`, a fundamental discriminant `D` with `(−1)^k D > 0`. The Kohnen–Zagier
formula relates the `|D|`-th Fourier coefficient of a form `g` of weight `k + 1/2` in Kohnen's
plus space to the central value of the Shimura lift `f` of `g` twisted by `χ_D`:

    |c_g(|D|)|² / ⟨g, g⟩  =  ((k−1)! / π^k) · |D|^{k−1/2} · L(f ⊗ χ_D, k) / ⟨f, f⟩.

The corpus had this for the six weights at which the space of cusp forms is a line. This note
records the extensions now in Lean (branch `deep/kz`): the averaged formula in every dimension;
Kohnen's operator `T(4)` on the plus space of every even `λ`, with the relation
`T₂ Φ_D = Φ_D T(4)` for every Shimura lift; and the individual formula in the first space of
dimension two, weight `24`, at every fundamental discriminant `D > 0`.

Sources (recalled): W. Kohnen, *Modular forms of half-integral weight on Γ₀(4)*, Math. Ann. 248
(1980); W. Kohnen and D. Zagier, *Values of L-series of modular forms at the center of the
critical strip*, Invent. Math. 64 (1981); T. Shintani, *On the construction of holomorphic cusp
forms of half integral weight*, Nagoya Math. J. 58 (1975).

All statements below are Lean theorems with axioms `propext`, `Classical.choice`, `Quot.sound`
only. No theorem in this note carries a hypothesis other than those written in its statement.


## 1. The averaged formula in every dimension

Notation: `P_D` is the `|D|`-th Poincaré series of the plus space, `Φ_D` the `D`-th Shimura lift,
`Φ_D*` its adjoint, `κ` the constant of the reproducing property `⟨P_D, H⟩ = 2 κ conj(c_H(|D|))`.

**The pairing form.** For every cusp form `f` of weight `4j` and every fundamental `D > 0`,

    ⟨f, Φ_D(P_D)⟩ = 2 κ · conj(b_D(f)),      b_D(f) = (−1)^j (D/2)^{2j} ((2j−1)!/π^{2j}) L(f ⊗ χ_D, 2j).

`Φ_D(P_D)` is the Petersson dual of the functional `f ↦ L(f ⊗ χ_D, 2j)`. No basis is chosen. The
proof is the adjointness of `Φ_D` and `Φ_D*` followed by the `D`-th Fourier coefficient of
`Φ_D* f`; both were already in the corpus for arbitrary `f`, and dimension one had entered only
when `P_D` was written as a multiple of a generator.

**The sum over eigenforms.** Expanding `Φ_D(P_D)` in Tau Ceti's basis of normalised Hecke
eigenforms (orthogonal, first coefficient one, real coefficients) and reading the first
coefficient:

    c_{P_D}(D) = κ · 2^{−4j} ((2j−1)!/π^{2j}) D^{2j−1/2} · Σ_f L(f ⊗ χ_D, 2j)/⟨f, f⟩.

For `D < 0` (weight `4m − 2`, `m ≥ 5`, the Jacobi-side model of the plus space) the same
statement holds for the Poincaré series `pjPlusK`, with `(2m−2)!/π^{2m−1}`, `|D|^{2m−3/2}` and
`L(f ⊗ χ_D, 2m−1)`.

**The trace identity.** For every basis `(H_i)` of the plus space of weight `2j + 1/2` that is
orthogonal for the Petersson product,

    Σ_i |c_{H_i}(D)|² / ⟨H_i, H_i⟩  =  ((2j−1)!/π^{2j}) D^{2j−1/2} · Σ_f L(f ⊗ χ_D, 2j)/⟨f, f⟩.

This is the Kohnen–Zagier formula summed over a Hecke eigenbasis, in the form that needs no
Hecke operators on the half-integral side.

**The splitting criterion.** The individual formula for a pair `(g, f)` with
`Φ_D(g) = C_D c_g(D) f` holds in any dimension as soon as every `W ⊥ g` in the plus space has
`Φ_D(W) ⊥ f`. In dimension one the condition is empty and the criterion returns the existing
theorem (`kohnenZagierPosAllD_of_dim_one'` has the same hypotheses and conclusion as
`kohnenZagierPosAllD_of_dim_one`).


## 2. Weight 24: the plus space `S⁺_{25/2}` and Kohnen's isomorphism

`λ = 12`. The forms `E₄ h₈` and `E₆ h₆` lie in `S⁺_{25/2}` and have

    (c(1), c(4)) = (1, 88)   and   (1, −56).

A form `F` of `S⁺_{25/2}` with `c(1) = c(4) = 0` is zero. The pairing of `F` with the
vector of `φ_{10,1}` is a level-one cusp form of weight `22`, a line, so it vanishes with `c(1)`;
its second coefficient then gives `c(5) = 0`. The pairing with the vector of `φ_{12,1}` is a
cusp form of weight `24`, where two coefficients decide (Sturm), and those two are combinations
of `c(1), c(4), c(5)`. A form whose two pairings vanish is zero.
Hence `H ↦ (c_H(1), c_H(4))` is an isomorphism
`S⁺_{25/2} ≅ ℂ²`, with inverse

    ofCoeffs c₁ c₄ = ((c₄ + 56 c₁)/144) · E₄ h₈ + ((88 c₁ − c₄)/144) · E₆ h₆,

the `2 × 2` determinant being `−144`; `dim S⁺_{25/2} = 2`.

The first Shimura lift has

    a₁(Φ₁ H) = C c_H(1),     a₂(Φ₁ H) = C (c_H(4) + 2¹¹ c_H(1)),     C = 2 (2i)¹²,

and two coefficients decide in `S₂₄`. So `Φ₁ : S⁺_{25/2} → S₂₄` is injective, `S₂₄` has exactly
two normalised eigenforms, they have different `a(2)`, and each is hit:

**The Kohnen form.** For a normalised eigenform `f` of weight `24`, `g_f := ofCoeffs 1 (a_f(2) − 2¹¹)`
satisfies `Φ₁(g_f) = C f`.

**The eigenvalue equation from the lift.** `a₄(f) = a_f(2)² − 2²³` for an eigenform, and
`a₄(Φ₁ g) = C (c_g(16) + 2¹¹ c_g(4) + 2²² c_g(1))` with `c_g(16) = −968 a + 12080128`. Comparing,

    a² = 1080 a + 20468736,      a = 540 ± 12 √144169.

The characteristic polynomial of `T₂` on `S₂₄` is thus recovered from the coefficients of
`E₄ h₈` and `E₆ h₆`.


## 3. The fourth Fourier coefficient of the adjoint lift

The Petersson product on the plus space has to see `g_{f₁} ⊥ g_{f₂}`. Classically this is the
self-adjointness of `T(4)` on the plus space. Here it is obtained from one new Fourier
coefficient of the adjoint lift.

**Theorem** (`adjointFourierFour`, every `j ≥ 1`). Let `f` be a cusp form of weight `4j` with
`T₂ f = a f`. Then for `v > 0`

    ∫₀¹ (Φ₁* f)₀(u + iv) e(−u) du  =  (a − 2^{2j−1}) · b₁(f) · e^{−2πv},

where `b₁(f) = (−1)^j 2^{−2j} ((2j−1)!/π^{2j}) L(f, 2j)` is the coefficient of `e(τ/4)` in the
other component `(Φ₁* f)₁`.

The proof runs the three stages of the `D`-th coefficient of `Φ_D*`, for the forms of
discriminant `4` in the kernel of `D = 1`:

1. the `u`-integral of the theta kernel keeps the integral binary forms `Q` with `Δ(Q) = 4`;
2. these are the two orbits `PSL₂(ℤ) · [0, 2, c]`, `c ∈ {0, 1}`, with trivial stabiliser, and the
   integral over the fundamental domain unfolds to `ℍ`;
3. the shear `z ↦ z − c/2` turns the two terms into `f(w) + f(w − 1/2)`. For a `T₂`-eigenform
   of weight `k`

       f(w) + f(w − 1/2) = 2a f(2w) − 2^k f(4w),

   proved on `q`-expansions from `a(2m) = a · a(m) − 2^{k−1} a(m/2)`. A ray integral of
   `f(Nw)` is `N^{−k/2}` times that of `f`, and the ray integral of `f` is the central value.
   The two terms give `2a · 2^{−k/2} − 2^k · 4^{−k/2} = 2^{1−k/2}(a − 2^{k/2−1})`.

In classical terms: Shintani's integrals over the forms of discriminant `4` are the image under
`T₂ − 2^{k/2−1}` of those over the forms of discriminant `1`.


## 4. Orthogonality and the individual formula

Write `ρ_i = a_i(2) − 2¹¹ = c_{g_i}(4)`, `G_{ij} = ⟨g_i, g_j⟩`, and
`B_i = 2 conj(b₁(f_i)) / (C ⟨f_i, f_i⟩)`. The pairing form (§1, frequency `1`) and its analogue
at frequency `4` (from §3) give the coordinates of the two Poincaré series in the basis
`(g₁, g₂)`:

    P₁ = κ₁ (B₁ g₁ + B₂ g₂),      P₄ = κ₄ (ρ₁ B₁ g₁ + ρ₂ B₂ g₂).

The reproducing property at the frequencies `1` and `4`, applied to `g_j`, reads

    B₁ G_{1j} + B₂ G_{2j} = 2,      ρ₁ B₁ G_{1j} + ρ₂ B₂ G_{2j} = 2 ρ_j.

Eliminating: `(ρ₁ − ρ₂) B₂ G_{21} = 0` and `(ρ₁ − ρ₂) B₁ G_{12} = 0`. Since `ρ₁ ≠ ρ₂`, a non-zero
`G_{12}` would force `B₁ = B₂ = 0`, against the first relation. Hence

**Theorem** (`kohnenForm_orthogonal`). `⟨g_{f₁}, g_{f₂}⟩ = 0`.

The splitting criterion of §1 now applies with `W = ℂ g_{f'}`:

**Theorem** (`kohnenZagier_weight24_at_one`). For each of the two normalised eigenforms `f` of
weight `24` and `g = g_f` (`c_g(1) = 1`):

    1/⟨g, g⟩ = (11!/π¹²) · L(f, 12)/⟨f, f⟩.

**Corollary** (`L_weight24_central_value_pos`). `L(f, 12) > 0` for both eigenforms.

**Theorem** (`kohnenZagier_weight24_of_relation`). Let `D > 0` be fundamental and suppose the two
Kohnen forms satisfy Kohnen's relation at `D`,

    c_g(4D) + χ_D(2) 2¹¹ c_g(D) = a_f(2) c_g(D).

Then `|c_g(D)|²/⟨g, g⟩ = (11!/π¹²) D^{23/2} L(f ⊗ χ_D, 12)/⟨f, f⟩` for both. The relation says
`a₂(Φ_D g) = a_f(2) a₁(Φ_D g)`, which gives `Φ_D(g) = C_D c_g(D) f` because two coefficients
decide in `S₂₄`. For a given `D` it is an identity between explicit algebraic numbers; §5 proves
it for every `D`.

**Theorem** (`kohnenZagier_weight24_five`). At `D = 5`: `c_g(5) = 2a − 4368`,
`c_g(20) = 1888 a + 31991808`, `χ₅(2) = −1`, Kohnen's relation is `−2` times the eigenvalue
equation, and for both eigenforms

    |2a − 4368|² / ⟨g, g⟩ = (11!/π¹²) · 5^{23/2} · L(f ⊗ χ₅, 12)/⟨f, f⟩,      a = 540 ± 12√144169.

Normalisations: `⟨f, f⟩` is the Petersson norm on `SL₂(ℤ)\ℍ` (`petOne`); `⟨g, g⟩` is
`plusPetPosNorm`, the norm of the vector-valued model scaled by `4^{−(λ+1/2)}`, as in the
dimension-one theorem.


## 5. Kohnen's operator `T(4)` and every fundamental discriminant

**The operator.** Let `λ` be even and `F ∈ S⁺_{λ+1/2}` with coefficients `c(N)` and components
`h₀(τ) = Σ c(4m) e(mτ)`, `h₁(τ) = Σ c(4m+1) e((m + 1/4)τ)`. Kohnen's coefficient formula at the
prime `2` (`heckeFourCoeff`) is

    c'(N) = c(4N) + 2^{2λ−1} c(N/4)            (4 ∣ N),
    c'(N) = c(4N) + (2/N) 2^{λ−1} c(N)          (N ≡ 1 mod 4),      c'(N) = 0 otherwise,

with `(2/N) = (−1)^{(N−1)/4}`. The components of the new sequence are finite combinations of
`h₀`, `h₁` at translated and scaled arguments (`posComp_heckeFour_zero`, `posComp_heckeFour_one`):

    h₀'(τ) = ¼ Σ_{j mod 4} h₀((τ+j)/4) + 2^{2λ−1} (h₀(4τ) + h₁(4τ)),
    h₁'(τ) = ¼ Σ_{j mod 4} (−i)^j h₀((τ+j)/4) + 2^{λ−1} e(−1/8) h₁(τ + 1/2).

The first term is the root-of-unity filter on `h₀`; the second collects `c(N)` over all `N`, and
the twist by `(2/N)` is the half-translate of `h₁`.

**The `S`-law of the image.** Each of the six arguments that occur at `−1/τ` is a modular image
of one of the arguments that occur at `τ`:

    (−1/τ)/4 = S(4τ),                (−1/τ + 1)/4 = S(S w − 4),  w = (τ−1)/4,
    (−1/τ + 2)/4 = S(S w − 2),  w = τ − 1/2,      (−1/τ + 3)/4 = S(S w + 4) + 1,  w = (τ+1)/4,
    4(−1/τ) = S(τ/4),                −1/τ + 1/2 = S(S w − 2),  w = (τ−2)/4.

The `S`- and `T`-laws of `(h₀, h₁)` give `h₀(S(Sw ∓ 4)) = −i (√u √w)^{2λ+1} h₀(w)` and
`h₀(S(Sw − 2)) = −i (√u √w)^{2λ+1} h₁(w)`, `h₁(S(Sw − 2)) = −i (√u √w)^{2λ+1} h₀(w)`, with
`u = Sw + n`. The product of the two principal square roots is the square root of `u w` with
positive imaginary part (`halfPow_mul_halfPow`): `i√τ`, `i√2 √τ`, `√τ`, `i√τ/√2` in the four
cases, and `i^{2λ+1} = i` for `λ` even. The six values (`hMu0_value_zero`, `…_one`, `…_two`,
`…_three`, `hMu_value_four`, `hMu1_value_half`), with `J = (√τ)^{2λ+1}` and `κ = (1−i)/2`:

    h₀(−1/(4τ))        = 2^{2λ+1} J κ (h₀(4τ) + h₁(4τ)),
    h₀((−1/τ + 1)/4)   = J h₀((τ+3)/4),
    h₀((−1/τ + 2)/4)   = 2^{λ+1} J κ e(−1/8) h₁(τ + 1/2),
    h₀((−1/τ + 3)/4)   = −i J h₀((τ+1)/4),
    2^{2λ−1} (h₀ + h₁)(−4/τ)            = ½ J κ h₀(τ/4),
    2^{λ−1} e(−1/8) h₁(−1/τ + 1/2)      = ½ J κ h₀((τ+2)/4).

Substituting, the two components of the `S`-law of `(h₀', h₁')` reduce to `i² = −1`.

**Theorem** (`heckeFour`). For `λ` even, `heckeFour : PosPlusCuspForm λ →ₗ[ℂ] PosPlusCuspForm λ`
is a linear endomorphism of the plus space with `c_{T(4)F}(N) = c'(N)`.

**Theorem** (`heckeFour_coeff_fundamental`). At a fundamental discriminant `D > 0`:

    c_{T(4)F}(D) = c_F(4D) + χ_D(2) 2^{λ−1} c_F(D).

For `D ≡ 1 (mod 4)` the symbol `(2/D)` is `χ_D(2) = χ₈(D)`; for `D = 4m`, `m ≡ 2, 3 (mod 4)`,
`χ_D(2) = 0` and `c_F(m) = 0`. Hence Kohnen's relation holds for every `T(4)`-eigenform
(`kohnen_relation_of_eigen`).

**Theorem** (`heckeT_two_shkLinPos`). For `λ ≥ 2` even, every fundamental `D > 0` and every
`H ∈ S⁺_{λ+1/2}`:

    T₂ (Φ_D H) = Φ_D (T(4) H).

With `A_c(n) = Σ_{de = n} χ_D(d) d^{λ−1} c(D e²)` the coefficients of `Φ_D H`, the statement is
`A_c(2m) + [2 ∣ m] 2^{2λ−1} A_c(m/2) = A_{c'}(m)`. The coefficient of `T(4)H` at `D e²` is
(`heckeFourCoeff_fundamental_sq`)

    c'(D e²) = c(D (2e)²) + [e odd] χ_D(2) 2^{λ−1} c(D e²) + [e even] 2^{2λ−1} c(D (e/2)²),

and the three sums match the three kinds of factorisation: `de' = 2m` with `e' = 2e` even; `de' = 2m`
with `e'` odd, where `d = 2d'` and `χ_D(2d')(2d')^{λ−1} = χ_D(2) 2^{λ−1} χ_D(d') d'^{λ−1}`; and
`d e'' = m/2` with `e = 2e''`. This divisor-pair step is the corpus's `conv_heckeStep`
(`LiftHecke.lean`), written there for the `D = −4` lift of the odd-`λ` side and used here
unchanged. Cusp forms of level one with the same `q`-expansion are equal.

Consequences for any even `λ ≥ 2`: a `T(4)`-eigenform is sent by every `Φ_D` to a `T₂`-eigenvector
with the same eigenvalue (`heckeT_two_shkLinPos_of_eigen`); and if one lift `Φ_D` is injective and
`Φ_D H = c f` with `T₂ f = a f`, then `T(4) H = a H` (`heckeFour_eq_smul_of_lift`).

**Weight 24.** The space `S⁺_{25/2}` is decided by `c(1)`, `c(4)`; the two coefficients of
`T(4) g_f` are `c_g(4) + 2¹¹ = a` and `c_g(16) + 2²³ = −968a + 20468736 = a (a − 2¹¹)`, the last
equality being the quadratic equation of `a`.

**Theorem** (`heckeFour_kohnenForm`). `T(4) g_f = a_f(2) g_f` for both eigenforms. A second
derivation (`heckeFour_kohnenForm_of_lift`) uses `T₂ Φ₁ = Φ₁ T(4)`, `Φ₁ g_f = C f` and the
injectivity of `Φ₁`, and no coefficient beyond `c(4)`.

**Theorem** (`kohnen_relation`). For every fundamental `D > 0` and both eigenforms,
`c_g(4D) + χ_D(2) 2¹¹ c_g(D) = a_f(2) c_g(D)`.

**Theorem** (`shkLinPos_kohnenForm`). `Φ_D(g_f) = C_D c_{g_f}(D) f` for every fundamental `D > 0`.

**Theorem** (`kohnenZagier_weight24_fundamental`). For every fundamental discriminant `D > 0` and
each of the two normalised eigenforms `f` of weight `24`, with `g = g_f`:

    |c_g(D)|² / ⟨g, g⟩ = (11!/π¹²) · D^{23/2} · L(f ⊗ χ_D, 12)/⟨f, f⟩.

**Corollary** (`L_weight24_twist_central_value`, `…_nonneg`, `…_eq_zero_iff`). For every
fundamental `D > 0`, `L(f ⊗ χ_D, 12) = (π¹²/11!) D^{−23/2} ⟨f, f⟩ |c_g(D)|²/⟨g, g⟩`; it is real and
non-negative, and it vanishes exactly when `c_g(D) = 0`.

In the basis `(E₄ h₈, E₆ h₆)` the operator is `T(4)(E₄ h₈) = 128616 E₄ h₈ − 126480 E₆ h₆`,
`T(4)(E₆ h₆) = 129528 E₄ h₈ − 127536 E₆ h₆` (trace `1080`, determinant `−20468736`); on the lines
`S⁺_{13/2}`, `S⁺_{17/2}` it is multiplication by `−24 = τ(2)` and `216`. These numbers are
checked on coefficients by `scripts/numerics/plus_hecke_four.py` and are not Lean statements.


## 6. Lean index

Folder `tau-track/TauTrack/ShimuraKohnen/`.

| File | Namespace | Main declarations |
|---|---|---|
| `KohnenZagierAveraged.lean` | `TauTrack.ShimuraKohnen.Averaged` | `peterssonInnerFd_shkCusp_poincarePos`, `poincarePos_coeff_eq_sum_L`, `averaged_kohnenZagier_pos`, `shkLinPos`, `kohnenZagierPos_of_orthogonal_splitting`, `kohnenZagierPosAllD_of_dim_one'` |
| `KohnenZagierAveragedNeg.lean` | same | `peterssonInnerFd_shkCuspAllD_pjPlusK`, `pjPlusK_coeff_eq_sum_L` |
| `PosPlusSpace.lean`, Section 6 (appended) | `TauTrack.ShimuraKohnen.PosPlusSpace` | `mulE6`, `mulE4_coeff_one/four`, `mulE6_coeff_one/four`, `cuspForm_eq_zero_of_coeff_one_two`, `eq_zero_of_coeff_one_four_eq_zero` |
| `KohnenZagierWeight24.lean` | `TauTrack.ShimuraKohnen.Weight24` | `gA`, `gB`, `ofCoeffs`, `eq_ofCoeffs`, `finrank_posPlusCuspForm_twelve`, `S1`, `S1_injective`, `card_newform_twentyFour`, `coeff_two_injective`, `kohnenForm`, `S1_kohnenForm`, `AdjointFourierFour`, `integral_fdo_poincarePos_adjPos_of_fourier`, `plusInnerPos_kohnenForm_eq_zero`, `kohnenZagier_weight24`, `shkLinPos_kohnenForm_of_relation` |
| `AdjointFourierFour.lean` | `TauTrack.ShimuraKohnen.AdjointFourierFour` and `…Weight24` | `adjFourierFour_eq`, `integral_fdo_discrim_four_eq`, `cuspForm_add_shift_half`, `integral_rayG`, `adjFourierFour_cuspForm_nat`, `adjointFourierFour`; `kohnenForm_orthogonal`, `kohnenZagier_weight24_at_one`, `L_weight24_central_value_pos`, `kohnenZagier_weight24_of_relation` |
| `KohnenZagierWeight24Five.lean` | `TauTrack.ShimuraKohnen.Weight24` | `a2_sq`, `kohnenForm_coeff_five/sixteen/twenty`, `kohnen_relation_five`, `kohnenZagier_weight24_five` |
| `PlusHeckeFour.lean` | `TauTrack.ShimuraKohnen.PlusHeckeFour` | `halfPow_mul_halfPow`, `hMu0_image_sub_four/add_four/sub_two`, `hMu1_image_sub_two`, `hMu0_value_zero/one/two/three`, `hMu_value_four`, `hMu1_value_half`, `heckeFourCoeff`, `posComp_heckeFour_zero/one`, `heckeFourForm`, `heckeFour`, `heckeFour_coeff`, `heckeFour_coeff_fundamental` |
| `ShimuraHeckeFour.lean` | same | `heckeFourCoeff_fundamental_sq`, `coeff_heckeT_two`, `liftCoeffPos_natCast`, `heckeT_two_shkLinPos`, `heckeT_two_shkLinPos_of_eigen`, `heckeFour_eq_smul_of_lift`, `kohnen_relation_of_eigen` |
| `KohnenZagierWeight24All.lean` | `TauTrack.ShimuraKohnen.Weight24` | `heckeFour_kohnenForm`, `heckeFour_kohnenForm_of_lift`, `kohnen_relation`, `shkLinPos_kohnenForm`, `kohnenZagier_weight24_fundamental`, `L_weight24_twist_central_value`, `L_weight24_twist_central_value_nonneg`, `L_weight24_twist_central_value_eq_zero_iff` |

Exact arithmetic and a floating comparison of the formula at `D = 5, 8, 12, 13` for both
eigenforms: `scripts/numerics/kohnen_zagier_weight24.py` (assertions; the floats are evidence
only). The coefficient formula of `T(4)`, its eigenvalues at weights `13/2`, `17/2`, its matrix
at weight `25/2`, the relation `T₂ Φ_D = Φ_D T(4)` on coefficients for `D = 1, 5, 8, 12, 13`, and
a floating check of the six values and of the `S`-law of the image:
`scripts/numerics/plus_hecke_four.py`.


## 7. Which links reached the classical results

* The averaged Kohnen–Zagier formula is reached from the reproducing property, the adjointness
  of the lift and the `D`-th Fourier coefficient of the adjoint, with Tau Ceti's orthogonal
  eigenbasis on the integral-weight side only.
* Orthogonality of the Kohnen eigenforms of weight `25/2` is reached from two frequencies of the
  adjoint lift `Φ₁*` and multiplicity one through `a(2)`; the operator `T(4)` is not used there.
* The identity `Φ₁*`-coefficient at `4` = `(a − 2^{k/2−1})` × coefficient at `1` is reached by
  unfolding over the two classes of forms of discriminant `4` and the `T₂`-relation on values.
* The quadratic field `ℚ(√144169)` of the weight-24 eigenvalues is reached from the Shimura lift
  of the plus space, without the trace formula.
* Kohnen's `T(4)` on the plus space is reached in the vector-valued model: the image is written
  through `h₀`, `h₁` at six arguments, and its `S`-law follows from the `S`- and `T`-laws alone;
  no projection operator and no group `Γ₀(4)` enter.
* The relation `T₂ Φ_D = Φ_D T(4)` is reached from the coefficient formula of the lift and the
  divisor-pair step `conv_heckeStep` of the corpus. On the odd-`λ` side the corpus has Kohnen's
  `T(p²)` at every prime (`plusHecke`, `HeckePlus.lean`, through the Siegel Hecke operator and the
  Maass lift) and `T(p) Φ = Φ T(p²)` for the `D = −4` lift (`heckeT_shkCusp`); §5 is the
  even-`λ` counterpart at `p = 2`, for every fundamental `D > 0`.
* Kohnen's relation at every `D`, hence the individual Kohnen–Zagier formula at every fundamental
  `D > 0` in dimension two, is reached from `T(4) g = a g`; that eigen-equation is reached either
  from two coefficients and the quadratic equation of `a`, or from `T₂ Φ₁ = Φ₁ T(4)` and the
  injectivity of `Φ₁`.
* Non-negativity of the twisted central values `L(f ⊗ χ_D, 12)`, `D > 0`, for the two eigenforms
  of weight `24` is reached from that formula.


## 8. Next

1. **Self-adjointness of `T(4)`** for the Petersson product of the plus space. With it, eigenforms
   of distinct eigenvalues are orthogonal in every dimension, and the splitting criterion of §1
   applies at every even `λ` for which `T₂` separates the eigenforms of `S_{2λ}`; the frequency-`4`
   computation of §3 is then needed only at weights where it is the shorter route.
2. **Weights `28` and `32`** (`λ = 14, 16`, dimension two). With §5 the inputs per weight are:
   (a) two forms of the plus space with independent `(c(1), c(4))` — `E₄ h₁₀`, `E₆ h₈` at
   `λ = 14` and `E₆ h₁₀`, `E₄² h₈` at `λ = 16` have `(c(1), c(4)) = (1, −56), (1, 88)`, determinant
   `144`; (b) the two-coefficient criterion on the plus side, the analogue of
   `eq_zero_of_coeff_one_four_eq_zero`, which is proved at `λ = 12` by pairing with the vectors of
   `φ_{10,1}` and `φ_{12,1}` and remains to be proved at `λ = 14, 16`; (c) the criterion
   `cuspForm_eq_zero_of_coeff_one_two` on the integral side (available for weights below `36`) and
   `a₁(2) ≠ a₂(2)`. Then `Φ₁ g = C f` by two coefficients, `T(4) g = a g` by
   `heckeFour_eq_smul_of_lift`, orthogonality by `adjointFourierFour j` (stated for every `j`),
   and the formula at every fundamental `D > 0`. `KohnenZagierWeight24.lean` is written with
   `2 * 6` throughout; the step is to restate it with `2 * j` and (a)–(c) as inputs. The script
   `plus_hecke_four.py` confirms on coefficients that `T(4)` preserves the two spans and has the
   characteristic polynomial of `T₂` on `S₂₈` (`x² + 8280x − 195250176`) and on `S₃₂`
   (`x² − 39960x − 2235350016`).
3. **Weights `30`, `34`, `38`** (`λ = 15, 17, 19` odd, `D < 0`): the Jacobi-side model, where the
   plus space has no module structure in Lean yet; `plusHecke` (every prime) and `heckeT_shkCusp`
   (the `D = −4` lift) exist there.
4. **Odd primes.** `T(p²)` on `PosPlusCuspForm` by the same method: the image is a combination of
   `h_μ` at `(τ + j)/p²`, `p² τ` and a twist, and the arguments at `−1/τ` are modular images of
   those at `τ`; the general Weil-representation matrices replace the three used here.
5. **Higher dimension**: with item 1, or with frequencies `1, 4, 9, …` (forms of discriminant
   `m²`, operator `T_m`), the elimination of §4 gives orthogonality whenever the eigenvalue
   vectors separate the eigenforms.


## 9. Private lemmas reached by `open private`

The new files reach the following private declarations of existing files through
`open private … from …`; no existing file was edited for this. Making them public later is the
finite task of removing `private` from these names.

* From `TauTrack/ShimuraKohnen/AdjointPosAllD.lean` (used in `AdjointFourierFour.lean`):
  `norm_twKerDPos_le_kerCv`, `continuous_kerTermPos`, `continuous_twKerVDPos_ptUV`,
  `continuous_kerTermPos_ptUV`, `wPosAllD_smul`, `orbitAllD_injective_pos`,
  `tsum_discrim_sq_eq_pos`, `tsum_orbitAllD_le_pos`, `exists_rayFD_bound_pos`.
* From `TauTrack/ShimuraKohnen/PosPlusSpace.lean` (used in `KohnenZagierWeight24Five.lean`):
  `hEightZ`, `hSixZ`, `hEightNum0Z`, `hSixNum0Z`, `convZ`, `convC`, `e2Z`, `e4Z`, `e6Z`,
  `theta0Z`, `thetaDeriv0Z`, `e2Z_low`, `e4Z_low`, `e6Z_low`, `theta0Z_low`,
  `nat_sqrt_eq_of_bounds`.
* From `TauTrack/ShimuraKohnen/PosPlusSpace.lean` (used in `PlusHeckeFour.lean`):
  `hasSum_posComp_zero`, `hasSum_posComp_one`.
