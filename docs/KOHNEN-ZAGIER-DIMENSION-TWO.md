# Kohnen–Zagier beyond dimension one

Level one, weight `2k`, a fundamental discriminant `D` with `(−1)^k D > 0`. The Kohnen–Zagier
formula relates the `|D|`-th Fourier coefficient of a form `g` of weight `k + 1/2` in Kohnen's
plus space to the central value of the Shimura lift `f` of `g` twisted by `χ_D`:

    |c_g(|D|)|² / ⟨g, g⟩  =  ((k−1)! / π^k) · |D|^{k−1/2} · L(f ⊗ χ_D, k) / ⟨f, f⟩.

The corpus had this for the six weights at which the space of cusp forms is a line. This note
records the two extensions now in Lean (branch `deep/kz`): the averaged formula in every
dimension, and the individual formula in the first space of dimension two, weight `24`.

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
decide in `S₂₄`. For a given `D` it is an identity between explicit algebraic numbers.

**Theorem** (`kohnenZagier_weight24_five`). At `D = 5`: `c_g(5) = 2a − 4368`,
`c_g(20) = 1888 a + 31991808`, `χ₅(2) = −1`, Kohnen's relation is `−2` times the eigenvalue
equation, and for both eigenforms

    |2a − 4368|² / ⟨g, g⟩ = (11!/π¹²) · 5^{23/2} · L(f ⊗ χ₅, 12)/⟨f, f⟩,      a = 540 ± 12√144169.

Normalisations: `⟨f, f⟩` is the Petersson norm on `SL₂(ℤ)\ℍ` (`petOne`); `⟨g, g⟩` is
`plusPetPosNorm`, the norm of the vector-valued model scaled by `4^{−(λ+1/2)}`, as in the
dimension-one theorem.


## 5. Lean index

Folder `tau-track/TauTrack/ShimuraKohnen/`.

| File | Namespace | Main declarations |
|---|---|---|
| `KohnenZagierAveraged.lean` | `TauTrack.ShimuraKohnen.Averaged` | `peterssonInnerFd_shkCusp_poincarePos`, `poincarePos_coeff_eq_sum_L`, `averaged_kohnenZagier_pos`, `shkLinPos`, `kohnenZagierPos_of_orthogonal_splitting`, `kohnenZagierPosAllD_of_dim_one'` |
| `KohnenZagierAveragedNeg.lean` | same | `peterssonInnerFd_shkCuspAllD_pjPlusK`, `pjPlusK_coeff_eq_sum_L` |
| `PosPlusSpace.lean`, Section 6 (appended) | `TauTrack.ShimuraKohnen.PosPlusSpace` | `mulE6`, `mulE4_coeff_one/four`, `mulE6_coeff_one/four`, `cuspForm_eq_zero_of_coeff_one_two`, `eq_zero_of_coeff_one_four_eq_zero` |
| `KohnenZagierWeight24.lean` | `TauTrack.ShimuraKohnen.Weight24` | `gA`, `gB`, `ofCoeffs`, `eq_ofCoeffs`, `finrank_posPlusCuspForm_twelve`, `S1`, `S1_injective`, `card_newform_twentyFour`, `coeff_two_injective`, `kohnenForm`, `S1_kohnenForm`, `AdjointFourierFour`, `integral_fdo_poincarePos_adjPos_of_fourier`, `plusInnerPos_kohnenForm_eq_zero`, `kohnenZagier_weight24`, `shkLinPos_kohnenForm_of_relation` |
| `AdjointFourierFour.lean` | `TauTrack.ShimuraKohnen.AdjointFourierFour` and `…Weight24` | `adjFourierFour_eq`, `integral_fdo_discrim_four_eq`, `cuspForm_add_shift_half`, `integral_rayG`, `adjFourierFour_cuspForm_nat`, `adjointFourierFour`; `kohnenForm_orthogonal`, `kohnenZagier_weight24_at_one`, `L_weight24_central_value_pos`, `kohnenZagier_weight24_of_relation` |
| `KohnenZagierWeight24Five.lean` | `TauTrack.ShimuraKohnen.Weight24` | `a2_sq`, `kohnenForm_coeff_five/sixteen/twenty`, `kohnen_relation_five`, `kohnenZagier_weight24_five` |

Exact arithmetic and a floating comparison of the formula at `D = 5, 8, 12, 13` for both
eigenforms: `scripts/numerics/kohnen_zagier_weight24.py` (assertions; the floats are evidence
only).


## 6. Which links reached the classical results

* The averaged Kohnen–Zagier formula is reached from the reproducing property, the adjointness
  of the lift and the `D`-th Fourier coefficient of the adjoint, with Tau Ceti's orthogonal
  eigenbasis on the integral-weight side only.
* Orthogonality of the Kohnen eigenforms of weight `25/2` is reached from two frequencies of the
  adjoint lift `Φ₁*` and multiplicity one through `a(2)`; no Hecke operator is defined on the
  plus space.
* The identity `Φ₁*`-coefficient at `4` = `(a − 2^{k/2−1})` × coefficient at `1` is reached by
  unfolding over the two classes of forms of discriminant `4` and the `T₂`-relation on values.
* The quadratic field `ℚ(√144169)` of the weight-24 eigenvalues is reached from the Shimura lift
  of the plus space, without the trace formula.


## 7. Next

1. **Kohnen's relation for every `D`.** `c_g(4D) + χ_D(2) 2¹¹ c_g(D) = a c_g(D)` for all
   fundamental `D > 0` is the statement that `g` is an eigenform of `T(4)`. Within the present
   method the route is the frequency-`4D` coefficient of `Φ_D* f` (forms of discriminant
   `4D²` with the genus character; the shear sum is
   `Σ_{c mod 2D} χ_D(c) f(w − c/2D) = √D [2a (f⊗χ_D)(2w) − 2^k χ_D(2) (f⊗χ_D)(4w)]`),
   which yields the pairing of `f` with `Φ_D(P_{4D})`; together with orthogonality this gives two
   relations per `D` on the matrix of `Φ_D` in the eigenbases. One further input is needed to
   make that matrix diagonal; the frequencies `1` and `4` of `Φ_D*` (cycle integrals over
   non-split forms of discriminant `D` and `4D`) would supply it.
2. **Each further discriminant at weight 24** is a finite check: the coefficients `c(D)`, `c(4D)`
   of `E₄ h₈` and `E₆ h₆`, then `linear_combination` against `a² = 1080 a + 20468736`.
3. **Other spaces of dimension two** (weights `28`, `30`, `32`, `34`, `38`): the argument of §2–§4
   uses only a two-coefficient criterion on both sides, the two frequencies `1` and `4`, and
   `a₁(2) ≠ a₂(2)`. Weight `30` has `λ = 15` odd, hence `D < 0` and the Jacobi-side model, where
   the plus space has no module structure in Lean yet.
4. **Higher dimension**: with frequencies `1, 4, 9, …` (forms of discriminant `m²`, operator
   `T_m`), the same elimination gives orthogonality whenever the eigenvalue vectors separate the
   eigenforms.
