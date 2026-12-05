# Genus two against the goals (4 Dec 2026)

## Verdict

Genus two helps the structural goals most:
- the parity as the top abstraction (S49, the planned introduction);
- the split and the central object;
- L-functions beyond `GL₂`.

It reaches BSD for elliptic curves through one piece of shared infrastructure: half-integral weight and the theta decomposition of Jacobi forms. That same piece also unblocks the open parts of G5, BSD option D, HODGE-STATUS J and wall W7.

It reaches Hodge only as a map of where classes appear (Humbert surfaces). Abelian surfaces satisfy the Hodge conjecture already (Lefschetz (1,1)), and the walls W1–W6 live on fourfolds.

Proposed order (not agreed), from §4:
1. P1, the parity in genus two in Lean (small);
2. P2, half-integral weight and the theta decomposition (one investment, four open items); stages 1–3 done 4 Dec 2026;
3. P3 or P4, if wanted.

## 1. What genus two has now

These are in Lean, with standard axioms unless marked. The inventory comes from the folders `Siegel/`, `S41`, `S42`, `S52`, `S62`, `S65`, `S66`, `S73` and `Hub/`.

- **Expansions and Φ.** Degree-two Fourier and Fourier–Jacobi expansions (`hasSum_fourierJacobi`, `fjCoeff_modular`), and the Siegel Φ operator (`isCusp_iff_siegelPhi_eq_zero`).
- **Siegel Eisenstein series** `E⁽²⁾_k`, `k > 6`:
  - the Garrett restriction and pullback;
  - singular coefficients and the sum rule;
  - local factors by Plücker root counts, Kaufhold–Cohen (S62, S65).
- **Hecke on `Sp(4, ℤ)`.** The action on coefficients (`coeff₂_hecke`); Maass forms are eigenforms (`hecke_eq_smul_of_maass`).
- **Jacobi forms of index one and the Maass lift.**
  - `maassLift`, `maassLiftOfCusp`.
  - The dimension bound in every weight (`finrank_jacobiCuspCoeffs_le`).
  - A line of Jacobi cusp forms lifts to an eigenform (`hecke_maassLiftOfCusp_eigen_of_line`).
  - `χ₁₀`, `χ₁₂`, `χ₁₄` are Hecke eigenforms at every prime.
  - The eigenvalues `λ₂` are by script.
- **The product locus `H₁`** (S73).
  - `χ₁₀` vanishes there to order exactly two: `∂_z²χ₁₀(diag(τ, τ′)) = −8π²Δ(τ)Δ(τ′)` (`orderTwo_chiTen_diag`).
  - Its index-one slice is `φ_{10,1} = −η¹⁸ϑ²` (`fjCoeff_chiTen_two_eq_phiTen`).
  - Hence `ϑ′(τ, 0) = −2πη(τ)³` (`deriv_thetaOne_zero`, Jacobi 1829).
- **Geometry of `ℍ₂`.**
  - `Sp(4)` on `Λ²`, signature `(2, 3)` (S41 `SymplecticOrthogonal`).
  - Noether charges of geodesics in `sp(4)`; parities commuting with the motion; the June diagonal is totally geodesic (S73 `NoetherGenusTwo`).
- **Level 11, weight 4.**
  - 11.4.a.a is congruent to `E₄` modulo `(61, √3 − 8)`, it is a Hecke eigenform, and its Fricke sign and root number are `+1` (S73 `ElevenFour*`).
  - Its genus-two home, a Yoshida lift, is from the literature. Nothing paramodular or Yoshida is in Lean.
- **Partly by script.**
  - The weight-20 non-lift's `λ(2)`, `λ(3)` are inputs to `Hub/SpinorFactor`. Lean proves only RH for the polynomials, or its failure for Saito–Kurokawa (`saitoKurokawa_not_rh`).
  - The genus-two curve counts.

## 2. Goal by goal

| Goal (source) | What genus two gives | In Lean / classical | Next step |
|---|---|---|---|
| **The parity as the top abstraction** (owner, 2 Dec; ROADMAP S49 (b), (f); PHYSICS-LINKS A25) | The first case where a partial parity `(−1)^{F_{E′}}` is a symmetry of the period point: `ι = diag(1, −1, 1, −1)`, `z ↦ −z`. Its fixed divisor is `H₁`, its character is the odd form `χ₅`, and its eigenspaces on `H²` are the split. In the orthogonal picture it is a reflection (§3.1). The genus-one shadow is the odd theta function and Jacobi's formula (§3.2). | Order two on `H₁`, Jacobi's formula, `sp(4)` charges, the `(2, 3)` form: Lean. `χ₅`, its oddness, `η⁹ϑ` as its slice: classical (Igusa; Gritsenko–Nikulin), not in Lean. | P1 |
| **The split and the central object** (key facts 25 and 29 Nov; REVIEW §3.2) | On `H₁` the standard (degree-5) representation of `SO(3, 2)` restricts to `1 ⊕ H¹(E) ⊗ H¹(E′)`. The cross term is the degree-4 part of `L(H²(E × E′))`. For `E_i × E_ρ` it is the mixed `L(ψ_i ⊗ ψ_ρ)`, listed in REVIEW §3.2 as not in Lean. | Representation theory and Künneth: by hand. The S69 Rankin–Selberg work is the analytic side; its relation to `ψ_i ⊗ ψ_ρ` is to be checked against `S69/PsiLSeries`. | State the restriction `5 = 1 ⊕ 4` on S41's objects (part of P1). |
| **L-functions of Galois representations** (focus shift 24 Nov; ROADMAP S40; SIEGEL-EIGEN-ROUTE) | The first genuinely degree-4 (`GSp₄`) L-function: the non-lift at weight 20. Saito–Kurokawa lifts are the degenerate case, and `saitoKurokawa_not_rh` shows it. | Eigenvalues by script only. | P3 |
| **BSD** (BSD-ALL-GENERA §6: C chosen, D the alternative; CS-L37) | (a) Kohnen–Zagier and Waldspurger: the square of the `|D|`-th coefficient of the plus-space form is proportional to the central value of the `D`-twist. Our level-one lifts give this for weights `18, 22, 26`, not for elliptic curves. (b) For elliptic curves the same machinery at level `N`: Gross–Kohnen–Zagier (Heegner points as coefficients of a Jacobi form of weight 2 and index `N`; 37a), and Tunnell (weight 3/2, option D). (c) Gross–Kudla: Garrett's pullback from genus 3 to `ℍ³` gives the triple product, the analytic side of the GKS cycle (option C2). Our genus-two pullback is the first rung. | Classical (`[memory]` for the exact normalisations). In Lean: Jacobi coefficients depend only on `4n − r²` (`discPart`), which are the plus-space coefficients; the genus-two Garrett pullback. | P2 for (a)–(b), P4 for (c) |
| **Hodge** (HODGE-STATUS §4, §6; S47-LIMITS W1–W7) | The Hodge loci of `A₂` are Humbert surfaces. `H₁` is the locus where the norm `−2` vector `v = [E × pt] − [pt × E′]` of `ω^⊥` stays algebraic. CM products such as `E_i × E_i` (Picard number 4) lie on many of them. This organises where the classes of S43–S51 live. It does not attack W1–W6, which concern fourfolds and beyond. W7 is shortened in degree 2 already. | `H¹`/`H²` linear algebra on S41's objects: Lean-ready. Humbert surfaces as divisors of Borcherds products: classical (Humbert; Gritsenko–Nikulin; van der Geer). | Part of P1 (the vector `v`); otherwise none now |
| **The `E₈`/Siegel base** (REVIEW §7.1, §4.2) | The open parts of G5 (dimension equality, the lift of every newform) need `J_{k,1} ≅ M⁺_{k−1/2}` (Eichler–Zagier 5.4) and Kohnen. B6 is genus three. | Open. | P2 |
| **de Rham** (REVIEW §5, D1–D3) | `ℍ₂` is the domain of Riemann's bilinear relations for genus-two periods; Legendre's relation (D3) is the genus-one case. | None now. | None |
| **Physics** (S73 §6–7, PHYSICS-LINKS C8–C10, A22–A25) | Noether charges on `ℍ₂`; the double pole of `1/χ₁₀` on `H₁` as a wall (Dijkgraaf–Verlinde–Verlinde). Modelling only. | Lean for the charges. | Only as it serves P1 (A25: even and odd theta characteristics as the two parity sectors) |

## 3. Two structural points

### 3.1 The parity is a reflection

Let `V = H¹(E) ⊕ H¹(E′)`, polarised by `ω = ω₁ + ω₂`. Then:
- `Sp(V)` acts on the five-dimensional `ω^⊥ ⊂ Λ²V`, of signature `(2, 3)`. This is `Sp(4) → SO(3, 2)`, with kernel `±1`.
- In `Λ²V = Λ²H¹(E) ⊕ Λ²H¹(E′) ⊕ H¹(E) ⊗ H¹(E′)`, the vector `v = ω₁ − ω₂` spans `ω^⊥ ∩ (Λ²H¹(E) ⊕ Λ²H¹(E′))`, with `v·v = −2`.
- So `ω^⊥ = ℤv ⊕ (H¹(E) ⊗ H¹(E′))`, with lattice `⟨−2⟩ ⊕ 2U`.
- `ι` acts as `+1` on `v` and `−1` on the cross term, so `ι ↦ −s_v`, where `s_v` is the reflection in `v`.
- The stabiliser of `v` is `O(2, 2)`, locally `SL₂ × SL₂`. Its symmetric space is `ℍ × ℍ = H₁`.

So the product locus is the mirror of a `−2` reflection, and the parity's eigenspaces are `ℤv` (where theta lives: the diagonal blocks) and its complement (where `Hom(E, E′)` lives: the cross term). That is the split again, now as one reflection.

Classical link (`[memory]`, to be source-checked): `2U ⊕ ⟨−2⟩` is the lattice of Gritsenko–Nikulin for `Sp(4, ℤ)`. `χ₅` is the reflective modular form whose divisor is the mirror `H₁`: a Borcherds product, and the square root of Igusa's `χ₁₀`.

### 3.2 The parity ladder

Here "odd" means odd under the parity, and "normal derivative" means the derivative across the parity's fixed locus.

- **Genus 1.** The parity `[−1]` on `E_τ`, `z ↦ −z`, fixes `z = 0`. The odd theta function `ϑ` vanishes there simply, and its normal derivative is `ϑ′(τ, 0) = −2πη(τ)³`. This is in Lean today (`deriv_thetaOne_zero`).
- **Genus 2.** The parity `ι` on `ℍ₂` is `[−1]` on the elliptic variable of the Fourier–Jacobi coefficients. The odd form `χ₅` vanishes simply on `H₁`, and its index-½ slice is `η⁹ϑ`. By the genus-one step, `∂_z(η⁹ϑ)(τ, 0) = −2πη(τ)¹²`, so the normal derivative of `χ₅` along `H₁` is proportional to `η(τ)¹²η(τ′)¹²`.
  - Its square is S73's `∂_z²χ₁₀ = −8π²Δ(τ)Δ(τ′)` (in Lean). The square in the index-one slice is exactly the proof of `deriv_thetaOne_zero_sq`.
  - The factor `η¹² = Δ^{1/2}` appears once per factor of the product: the split again.

## 4. Proposed next steps (not agreed)

- **P1 — the parity in genus two, in Lean (small). Done 4 Dec 2026: `Siegel/ParityGenusTwo.lean`, standard axioms.** Its shape is fixed by `ι` on S41's objects.
  - `ι ↦ −s_v` on `ω^⊥ ⊂ Λ²ℚ⁴`, with `v·v = −2` and `5 = 1 ⊕ 4` at the product point.
  - The 16 theta characteristics of genus two split 10 even and 6 odd, and the parity of a characteristic is its Arf invariant (by `decide`).
  - `∂_z(η⁹ϑ)(τ, 0) = −2πη¹²` and `−(η⁹ϑ)² = φ_{10,1}`, both one line from today's file.
  - This gives the planned introduction a worked genus-two instance in which every statement except `χ₅` itself is in Lean.
- **P2 — half-integral weight and the theta decomposition (medium to large; infrastructure). Stages 1–3 done 4 Dec 2026: `Siegel/PlusSpace.lean`, `Siegel/PlusSpaceCusps.lean`, `Siegel/PlusSpaceConverse.lean`, standard axioms.**
  - Stage 1 (done). For `φ ∈ J_{k,1}` with coefficients `c(4n − r²)`, put `h = Σ c(N)q^N` over `N ≡ 0, 3 (mod 4)` (`qser (discPart c₀)`).
    - `plusP φ τ = φ(4τ, 0) + q·φ(4τ, 2τ)` has integral weight `k` on `Γ₀(4)` (`plusP_modular`), from the modular and elliptic laws of `φ` alone; the second term is `φ` at the 2-torsion point `z = τ′/2` of `τ′ = 4τ`.
    - `h(τ)θ(τ) = plusP φ τ` with `θ = Σ q^{s²}` (`qser_discPart_mul_theta`), by the bijection `(n, r) ↦ (4n − r², r) ⊔ (4n − r², r + 1)` onto the pairs `(N, s)` with `N ≡ 0, 3 (mod 4)`.
    - `h` is holomorphic on `ℍ` (`differentiableOn_qser_discPart`), with no growth hypothesis on `c`.
    - For even `k` and `γ ∈ Γ₀(4)`: `h(γz) = j(γ, z)^{2k−1} h(z)`, with Tau Ceti's `j = θ(γz)/θ(z)` (`qser_discPart_smul`). Only the square law `j² = χ₋₄(d)(cz + d)` is used, so no square-root branch and no generators of `Γ₀(4)` appear.
    - Example: `φ_{10,1}` gives `h = q³ + ⋯` of weight `19/2` (`qser_phiC0_smul`).
  - Stage 2 (done). `PlusCuspForm k` is `S⁺_{k−½}(Γ₀(4))` for even `k`, given by its `q`-expansion: coefficients supported on `N ≥ 1`, `N ≡ 0, 3 (mod 4)`; the law `h(γz) = j^{2k−1}h(z)` on `Γ₀(4)`; and `‖h(γz)‖²/|cz + d|^{2k−1} → 0` at `i∞` for every `γ ∈ SL₂(ℤ)` (`normSlashSq`, the square of `|h|γ|`, so no square root of `cz + d` is chosen).
    - `toPlusCuspForm`: every Jacobi cusp form of weight `k = 2m ≥ 4` and index 1 gives an element. The steps:
      - Hecke's bound (`norm_jc_le`) gives `|c(N)| ≤ BN^m`, hence `‖h(w)‖ ≤ K v^{−m}(1 + v^{−1})` (`norm_qser_le`);
      - `γT^{4n}γ⁻¹ ∈ Γ₀(4)` gives period 4 to `normSlashSq` for every `γ` (`normSlashSq_T_four_mul_smul`);
      - on the strip `|Re z| ≤ 2`, `Im z ≥ 1`, the growth bound gives `normSlashSq ≤ M/Im z` (`normSlashSq_le_of_strip`).
    - `φ ↦ h` is injective (`toFun_eq_of_qser_discPart_eq`).
    - Example: `phiTenPlus ∈ S⁺_{19/2}`, with `c(3) = 1`.
    - Not done: the non-cusp space `M⁺`, which needs a growth bound for Jacobi forms that are not cusp forms. The corpus has Hecke's bound only for cusp forms.
  - Stage 3 (done). The converse `h ↦ φ` (`PlusCuspForm.toJacobiForm`), so `J^cusp_{k,1} ≅ S⁺_{k−1/2}(Γ₀(4))` for even `k ≥ 4` (Eichler–Zagier, Theorem 5.4, for cusp forms).
    - Split `c` by `N mod 4`: `h_μ(τ) = Σ_{N ≡ −μ² (4)} c(N) e^{2πiNτ/4}` for `μ = 0, 1` (`hMu0`, `hMu1`).
    - The `S`-law of `(h₀, h₁)` from two elements of `Γ₀(4)`: `γ₁ = (1 0; 4 1)` sends `(τ − 1)/4` to `−1/(4τ) + ¼`, and `γ₃ = (3 2; 4 3)` sends `(τ − 3)/4` to `−1/(4τ) + ¾`. A shift by a quarter multiplies the two classes by `1` and `i^{3j}` (`qser_add_quarter`), so the two laws are two linear equations. They give `h₀(−1/τ) = √τ^{2k−1} (1 + i)/2 · (h₀ + h₁)(τ)` and `h₁(−1/τ) = √τ^{2k−1} (1 + i)/2 · (h₀ − h₁)(τ)` (`hMu0_S`, `hMu1_S`). The plus condition is what makes two equations enough. The multipliers at `γ₁`, `γ₃` are Tau Ceti's explicit formula: `j = √τ` and `j = −i√τ`.
    - `θ_{1,0}(τ, z) = ϑ(2z, 2τ)` and `θ_{1,1}(τ, z) = e^{2πi(τ/4 + z)}ϑ(2z + τ, 2τ)` are the even and odd halves of `ϑ(z, τ/2)` (`jacobiTheta₂_half`). Their `S`-laws come from Mathlib's functional equation at `τ/2` and at `z − ½`: `θ_{1,μ}(−1/τ, z/τ) = (−iτ/2)^{1/2} e^{2πiz²/τ} Σ_ν (−1)^{μν} θ_{1,ν}(τ, z)`.
    - The branch: `(−iτ/2)^{1/2}(1 + i) = √τ` on `ℍ` (`cpow_half_mul_one_add_I`): both square to `τ` and both have positive real part. So the `S`-law of `φ = h₀θ_{1,0} + h₁θ_{1,1}` has factor `√τ^{2k−1}·√τ = τ^k`. The `T`-law is `(−i)(i) = 1`. The full modular law follows from the corpus's `modular_of_S_T`.
    - The elliptic law is the quasi-periodicity of `ϑ` (`jacobiTheta₂_add_int_mul_add_int`). The expansion `φ = Σ c(4n − r²)qⁿζʳ` comes from the bijection `(M, s) ↦ (M + s², 2s) ⊔ (M + s² + s + 1, 2s + 1)` onto `ℤ²` (`thetaIdx`).
    - Both round trips are the identity: `h ↦ φ ↦ h` on coefficients (`toPlusCuspForm_toJacobiForm_coeff`) and `φ ↦ h ↦ φ` on `ℍ × ℂ` (`toJacobiForm_toPlusCuspForm`).
    - Example: `φ_{10,1}` is recovered from its `h = q³ + ⋯` (`phiTenPlus_toJacobiForm`).
    - Not done: the maps as linear equivalences (both are linear on coefficients, but this is not stated), and the non-cusp `M⁺` (stage 2's gap). The dimension equality G5 needs is `dim J^cusp_{k,1} = dim S_{2k−2}`; done 5 Dec 2026 in stage 5 (a).
  - Stage 4 (done). Level `4N` (`Siegel/PlusSpaceLevel.lean`) and characters (`Siegel/HalfIntegralLaw.lean`).
    - For `φ ∈ J_{k,N}` the torsion values `T_j(τ) = e(j²τ)φ(4Nτ, 2jτ)` depend only on `j mod 2N` (elliptic law, `torsionTerm_congr`). On `Γ₀(4N)` they satisfy `T_j(γτ) = (cτ + d)^k T_{ja}(τ)` (`torsionTerm_modular`), by the modular law at `(a, 4Nb; c/4N, d)` with `w = 2j(aτ + b)`. Since `a` is a unit mod `2N`, `P_N = Σ_{j mod 2N} T_j` has weight `k` on `Γ₀(4N)` with trivial character (`plusPN_modular`). Stage 1's `P` is `N = 1`, with the same two laws.
    - With `c*(D) = Σ_{μ mod 2N, μ² ≡ −D (4N)} c((D + μ²)/4N, μ)` and `h = Σ c*(D)q^D`, we get `h·θ = P_N` (`qser_cStar_mul_theta`). The proof sorts `(n, r)` by `r mod 2N` and uses the injective maps `(n, r) ↦ (4Nn − r², r + j)` (`torsionIdx`). So `h` is holomorphic (`differentiableOn_qser_cStar`), and `h(γz) = j^{2k−1}h(z)` on `Γ₀(4N)` for even `k` (`qser_cStar_smul`). The plus condition at level `4N` (`cStar_eq_zero`): `c*(D) = 0` unless `−D` is a square mod `4N`.
    - This applies to every Fourier–Jacobi coefficient of a degree-two Siegel form of even weight (`qser_cStar_fourierJacobi_smul`). For `χ₁₀` it gives weight `19/2` on `Γ₀(4N)` for every `N` (`halfIntegralLaw_chiTen`).
    - Characters. `HalfIntegralLaw L n χ f` means `f(γz) = χ(d) j(γ, z)^n f(z)` on `Γ₀(L)`. Exponents add and characters multiply (`HalfIntegralLaw.mul`). The members:
      - `θ(mz)`, with `n = 1` and character `(m/·)` on `Γ₀(4m)` (`thetaScaled_smul`). The matrix `(a, mb; c/m, d)` is Tau Ceti's `conjScale`, and the Kronecker symbol is multiplicative in the numerator.
      - Integral weight `k` with character `χ` on `4 ∣ L` becomes `n = 2k` with `χ·(−1/·)^k` (`halfIntegralLaw_of_integral`). So every eta quotient of level `4 ∣ N` is a member, with character `∏_δ (δ/·)^{r_δ}` (`halfIntegralLaw_etaQuotient`, from Tau Ceti's Newman–Ligozat law).
      - Our `h` at level `4N`.
    - Tunnell's forms (BSD option D). `θ(z)θ(2z)θ(8z)` and `θ(z)θ(2z)θ(32z)` have `n = 3` with trivial character on `Γ₀(32)` and `Γ₀(128)`. `η(8z)η(16z)θ(2z)` has trivial character on `Γ₀(128)`, and `η(8z)η(16z)θ(4z)` has character `(2/·)` (`halfIntegralLaw_tunnellEta₂`, `halfIntegralLaw_tunnellEta₄`).
    - Calibration with exact integers (`scripts/numerics/s72_tunnell_weight_three_halves.py`):
      - `η(8z)η(16z)θ(2z) = Σ_{n odd} (B(n) − A(n)/2)qⁿ`, where `A`, `B` count `2x² + y² + 8z²` and `2x² + y² + 32z²`. This holds for `n < 400`, and as series `η(8z)η(16z)θ(2z) = (θ(z) − θ(4z))θ(2z)(θ(32z) − ½θ(8z))` up to `q⁴⁰⁰`.
      - Its Shimura lift with `t = 1` is `η(4z)²η(8z)²` for `n < 40`. That is S54's form of `y² = x³ − x` (`modularity_curve32`). The lift formula is from memory.
    - Not done:
      - (i) Done 5 Dec 2026 for `N = 1` or prime (`Siegel/PlusSpaceLevelConverse.lean`, pushed 6b9b227): `h` determines `φ`.
        - For even `k`, `c(n, −r) = c(n, r)`, from the modular law at `−I` (`coef_neg_of_even`).
        - For `N = 1` or prime, the square roots of `−D` mod `4N` are `±μ` mod `2N` (`dvd_sub_or_dvd_add_of_sq`). So `c*(4Nn − r²) = m(r)·c(n, r)`, with `m(r) = 1` if `N ∣ r` and `2` otherwise (`cStar_eq_rootCount_mul`).
        - Hence `φ = Σ c*(4Nn − r²)/m(r)·qⁿζʳ` (`hasSum_cStar_div`), and `φ ↦ h` is injective (`toFun_eq_of_cStar_eq`).
        - For a Siegel form `F` of degree two and even weight, the coefficient at `(n, r/2; r/2, N)` is `c*(4Nn − r²)/m(r)` (`coeff_fjMatrix_eq_cStar_div`). It depends only on `4Nn − r²` and on whether `N ∣ r`.
        - Composite `N` fails: for `N = 4`, `μ = 0` and `μ = 4` are both square roots of `0` mod 16, and they are not `±` each other mod 8. This is Eichler–Zagier's restriction to `N = 1` or prime `[memory]`.
        - The image. Done 5 Dec 2026 for `N` an odd prime, then for `N = 2` the same day (`Siegel/PlusSpaceLevelRank.lean`, `Siegel/PlusSpaceLevelImage.lean`), so for every prime `N`. Every plus cusp form `h` of weight `k − ½` on `Γ₀(4N)`, `k = 2m ≥ 4`, is the `h` of the Jacobi cusp form `φ = Σ_μ h_μ θ_μ` of index `N` (`exists_jacobiForm_of_plusCuspFormLevel`), and both round trips are the identity (`toPlusCuspFormLevel_toJacobiForm_coeff`, `toJacobiForm_toPlusCuspFormLevel`). So `J^cusp_{k,N} ≅ S⁺_{k−½}(Γ₀(4N))` at every prime `N`: Eichler–Zagier's Theorem 5.6 there. At `N = 1` it is stage 3.
          - Components: `h_μ(τ) = Σ_{D ≡ −μ² (4N)} c(D)/m(μ)·e(Dτ/4N)` for `μ mod 2N`, and `θ_μ(τ, z) = Σ_{r ≡ μ (2N)} e(r²τ/4N + rz)`. The whole content is the S-law of the vector `(h_μ)`: `h_μ(−1/τ) = τᵏ(−2Niτ)^{−1/2} Σ_ν e(μν/2N) h_ν(τ)` (`hComp_S`).
          - From `Γ₀(4N)` alone: `γ = (a b; 4N d)` sends `(τ − d)/4N` to `(−1/τ + a)/4N`. Splitting `h` by residues mod `4N` gives one relation `Σ_μ e(−aμ²/4N) X_μ = 0` for each `a` prime to `4N`, where `X` is the defect in the S-law. Completing the square leaves a quadratic Gauss sum `g(−a)` mod `4N`, and its constant is read off from `θ`, which never vanishes: `(−2Niτ)^{1/2} = g(−a)·j(γ, (τ − d)/4N)` (`cpow_eq_gauss4N_mul_thetaAutomorphy`). No Gauss sum is evaluated.
          - The rank lemma (`eq_zero_of_sum_phase4N`): for `N` an odd prime, an even `X` on `ℤ/2N` killed by all these relations is zero. The relations at `a` and `a + 2N` split the parities. Summing at `a = 4t + 1` against `e(ts/N)` isolates a square class mod `N`, with one `t` missing; a nonsquare `s` supplies it. On one parity class the square class of `β²` is `±β`.
          - Then `φ` has the S-law (the twisted S-law of `θ_μ`, `sum_thetaIndex_S`), the T-law from its expansion `Σ c(4Nn − r²)/m(r) qⁿζʳ` (`hasSum_jacobiFun`), the elliptic law (`thetaIndex_elliptic`), and `modular_of_S_T` gives the law for all of `SL₂(ℤ)`.
          - `N = 2`. The rank lemma is false there: `e(−4a/8) = −1` for every odd `a`, so the relations give only `X₁ = 0` and `X₀ = X₂`. With `u = h₀ − h₂` and `g = h₀ + h₂` these are the S-laws `h₁(−1/τ) = C(τ)u(τ)` and `u(−1/τ) = 4C(τ)h₁(τ)`, and `g` is left out. The T-laws close the gap (`hComp_two_S_add`): `u(τ + 1) = g(τ)`, `g(τ + 1) = u(τ)`, `h₁(τ − 1) = e(1/8)h₁(τ)`. With `w = τ − 1` and `x = −1/w − 1`, `−1/τ + 1 = −1/x`, so `g(−1/τ) = u(−1/x) = 4C(x)h₁(x) = 4e(1/8)C(x)h₁(−1/w) = 4e(1/8)C(x)C(w)u(w) = 4e(1/8)C(x)C(w)g(τ)`. The last step is the branch identity `(−4ix)^{1/2}(−4iw)^{1/2} = 2e(1/8)(−4iτ)^{1/2}` for `xw = −τ` (`cpow_half_mul_cpow_half_two`: both sides square to `16τ` and have positive real part). In group terms: the S-laws known for `u` and `h₁`, with the T-law of `h₁`, give `u` on all of `Γ⁰(2) = ⟨T², STS⁻¹⟩`, and `TST⁻¹ ∈ Γ⁰(2)` carries that to `g`.
          - Calibration: `dim M⁺_{k−½}(Γ₀(8)) = dim J_{k,2}` for even `k ≤ 20`, by exact linear algebra on the basis `θ(z)^aθ(2z)^b` (`scripts/numerics/s72_plus_space_level8_dims.py`; the formula for `dim J_{k,2}` is from memory).
          - Odd squarefree `N` (5 Dec 2026, pushed f95ba28; `Siegel/PlusSpaceLevelSqfree.lean`): the image theorem holds for `N = 2` and every odd squarefree `N`, with `h ↦ φ ↦ h` the identity and `φ ↦ h ↦ φ` the identity on forms whose coefficients depend only on the discriminant (`toJacobiForm_toPlusCuspFormLevel_of_disc`); for squarefree `N` those are the `W_d`-invariant forms. So `J^{W,cusp}_{k,N} ≅ S⁺_{k−½}(Γ₀(4N))` there.
            - `m(r)` is now the general root count `#{ν mod 2N : ν² ≡ r² (4N)}` (`rootCount`, `rootCount_of_prime`), and `Σ_{μ² ≡ −D} 1/m(μ) = 1` at every `N`. At any `N`, `φ ↦ h` is injective on discriminant-only forms (`toFun_eq_of_cStar_eq_of_disc`).
            - The rank lemma at odd squarefree `N` (`eq_zero_of_sum_phase4N_sqfree`) for an `X` depending only on `μ² mod 4N`: by induction over the primes of `N = pM` (`eq_zero_of_sum_exp_coprime`), each step with one missing relation supplied by a nonsquare mod `p`, as at prime `N`.
            - The defect depends only on `μ² mod 4N` (`sDefect_congr`): square roots mod `4N` differ by `ε` with `ε² ≡ 1 (4N)` (`exists_sq_one_of_sq_eq`, `ε ≡ 1 (2a)`, `ε ≡ −1 (b)`, `a = gcd(μ' − μ, N)`), the Atkin–Lehner involutions on `ℤ/2N`.
            - Calibration (exact, `scripts/numerics/s72_plus_space_composite.py`): `dim J^{W,cusp}_{k,N} = dim S⁺_{k−½}(Γ₀(4N))` with `φ ↦ h` onto and killing the `W`-anti-invariant part, for `N = 4, 6, 8, 9, 10, 12, 15`. So the statement is true beyond the Lean range.
          - Even squarefree `N = 2M` (5 Dec 2026, pushed b7fd1c1): the image theorem now holds for every squarefree `N` (chain hypothesis `Squarefree N`).
            - The relations give only `X_μ = 0` for odd `μ` and `X_{μ+N} = X_μ` (`rank_two_mul`), the `N = 2` gap with `μ, μ + N` for `0, 2`.
            - The `N = 2` route runs unchanged (`sDefect_add_shift_eq_zero`). The double sum collapses to the Gauss sum over odd residues, and the constant is `(1 + i)√N` (`cpow_half_mul_cpow_half_level`). No Weil matrices of the odd part were needed.
            - `Σ_{μ mod 2N} e(μ²/4N) = (1 + i)√N` (`gauss4N_one`) is read off from Shimura's theta multiplier (TauCeti) at `γ = (−1 0; 4N −1)`.
            - Details in PROOF-OUTLINES 45.
          - Index four (5 Dec 2026; `Siegel/PlusSpaceComponents.lean`, `Siegel/PlusSpaceFricke.lean`, `Siegel/PlusSpaceLevelFour.lean`): `J^cusp_{k,4} ≅ S⁺_{k−½}(Γ₀(16))` for even `k ≥ 4`, the first non-squarefree index. At `N = 4` the only involution is `μ ↦ −μ`, so this is all of `J^cusp`.
            - The class `{0, 4}` of `μ² mod 16` holds two `±`-orbits; `F₀` is separated from `F₄` by the Fricke component `F₀(σ) = h(−1/16σ)/(8C(σ))` (period 1, decays at `i∞`, so it has a `q`-expansion; built for every `N`).
            - General framework: any even family of components with the class sums of `h` gives `φ` once its `S`-law holds (`CompData`, `toJacobiForm`). The `S`-law follows from vanishing class sums of the defect by an `S²` argument (`S² = −1` on defects, `sDefectOf_neg_inv`) and a finite separation property `SepProperty N` of `ℤ/2N` (`sepProperty_four`). Under `SepProperty N`, `φ ↦ h` is injective on all of `J^cusp_{k,N}`.
            - Details in PROOF-OUTLINES 46.
          - Open: `N = 8, 9, 12, 25, 27, …`: by scratch checks `SepProperty` holds at these prime powers (and `W`-invariantly at `12`), but the unit relations and the Fricke relation leave some class sums of the defect free, so the other cusps of `Γ₀(4N)` must supply relations. `N = 36, 72, 100`: `SepProperty` fails even on `W`-invariant vectors, so the `S²` argument alone does not reach them.
      - (ii) Cusp conditions. Done 5 Dec 2026 at level 128 (`Siegel/TunnellCusps.lean`, pushed 102c0a8) and at level `4N` (`Siegel/JacobiBoundIndex.lean`, `Siegel/PlusSpaceLevelCusps.lean`, pushed cecbf27).
        - In stage 2's form, `‖g(γz)‖²/|cz + d|³ = |(g²|₃γ)(z)|` (`normSlashSq_eq_norm_slash`). So it is enough that `g²` be a form of weight 3.
        - With `θ(mz) = η(2mz)⁵/(η(mz)²η(4mz)²)` (`thetaScaled_mul_eta`), the squares of Tunnell's two forms are eta quotients with positive orders at every cusp. So they are cusp forms of weight 3 on `Γ₁(128)` (Tau Ceti's `etaQuotientCuspForm`), and Tunnell's forms vanish at every cusp (`tendsto_normSlashSq_tunnellEta₂`, `_₄`).
        - The squares of the ternary thetas are eta quotients with orders `≥ 0`. So the ternary thetas are bounded at every cusp (`exists_normSlashSq_tunnellTheta₈_le`, `_₃₂_le`).
        - With the laws of stage 4, `η(8z)η(16z)θ(2z)` is a cusp form of weight `3/2` on `Γ₀(128)` with trivial character, and `η(8z)η(16z)θ(4z)` one with character `(2/·)`, in the sense of stage 2.
        - Level `4N`, any `N ≥ 1`: for a Jacobi cusp form of weight `k = 2m ≥ 4` and index `N`, `h` vanishes at every cusp of `Γ₀(4N)` (`tendsto_normSlashSq_cStar`). With the law of stage 4, `h` is a cusp form of weight `k − ½` on `Γ₀(4N)` in the sense of stage 2.
          - Hecke's bound at index `N` (`norm_coef_le_index`): `Φ_N = v^{k/2}e^{−2πNy²/v}|φ|` is invariant and bounded, since `4N(n + rα + Nα²) = (2Nα + r)² + (4Nn − r²) ≥ 1`. So `|c(n, r)| ≤ B e^{π/(2N)}(4Nn − r²)^{k/2}`.
          - `c*(D)` is a sum of `2N` coefficients of discriminant `D`, so `|c*(D)| ≤ B D^m` (`exists_norm_cStar_le`).
          - Stage 2's strip argument with period `4N` (`normSlashSq_T_mul_smul`, `tendsto_normSlashSq_level`).
          - For a Siegel cusp form `F` of degree two and even weight `k ≥ 4`, the `h` of every Fourier–Jacobi coefficient vanishes at every cusp of `Γ₀(4N)` (`tendsto_normSlashSq_fourierJacobi`). For `χ₁₀` this needs `χ₁₀.IsCusp`, which is not yet stated in Lean.
      - (iii) Done 5 Dec 2026, with no Sturm bound (`Siegel/TunnellSeries.lean`, pushed fdf418b). `η(8τ)η(16τ) = (θ(τ) − θ(4τ))(θ(32τ) − θ(8τ)/2)` (`eta_eight_mul_eta_sixteen`). In series form it is `ψ(x)φ(−x) = P(x)P(x²)` at `x = q⁸`, the product of Gauss's two identities already in the corpus: `ψ(x)P(x) = P(x²)²` (S56 `psiT_mul_pent`) and `P(x)² = P(x²)φ(−x)` (S54 `pent_sq_eq_thetaS`). Two lattice embeddings turn `ψ` and `φ(−x)` into thetas: odd squares, `φ(x) − φ(x⁴) = 2xψ(x⁸)`, and the sign twist, `2φ(x⁴) − φ(x) = φ(−x)`. Then:
        - Tunnell's forms are theta products: `η(8τ)η(16τ)θ(2mτ) = (θ(τ) − θ(4τ))θ(2mτ)(θ(32τ) − θ(8τ)/2)` (`tunnell_eq_theta`), with integer `q`-expansions (`hasSum_tunnellSeries`).
        - The counts: for odd `n`, `2cₙ = 2·#{x² + 2my² + 32z² = n} − #{x² + 2my² + 8z² = n}` on `ℤ³` (`two_mul_coeff_tunnellSeries`), so `cₙ = 0` exactly when Tunnell's condition holds (`coeff_tunnellSeries_eq_zero_iff`). For odd squarefree `n`, `m = 1` is the case of `n` and `m = 2` the case of `2n`.
        - Not here: Waldspurger (`cₙ²` against `L(Eₙ, 1)`) and Coates–Wiles. So the analytic side of Tunnell's criterion is in Lean, and the bridge to congruent numbers is not.
      - (iv) A Jacobi form of weight 2 and index 37 (HODGE-STATUS J). Its `h` would satisfy `HalfIntegralLaw 148 3 1`, the law of Gross's ternary theta differences, but no such `φ` is constructed.
  - Stage 5: Kohnen's `S⁺_{k−1/2} ≅ S_{2k−2}` (large). Owner (5 Dec 2026) left the choice between this and index 9; chosen for G5, BSD (Kohnen–Zagier) and HODGE J. Three layers:
    - (a) The count. Done 5 Dec 2026 (`Siegel/JacobiDimEq.lean`, `Siegel/KohnenPlusDimension.lean`; PROOF-OUTLINES 47).
      - `dim J^cusp_{k,1} = dim S_k + dim S_{k+2} = dim S_{2k−2}(SL₂(ℤ))` for every even `k` (`finrank_jacobiCuspCoeffs`, `finrank_jacobiCuspCoeffs_eq_cuspForm`), with Mathlib's level-one dimension formula (Birkbeck, `ModularForm.dimension_level_one`, `CuspForm.discriminantEquiv`).
      - Every Jacobi cusp form of index 1 is `g·φ_{12,1} + g′·φ_{10,1}` with unique `g ∈ M_{k−12}`, `g′ ∈ M_{k−10}` (`jacobiPair_bijective`).
      - The coefficient space of `S⁺_{k−½}(Γ₀(4))` is that of `J^cusp_{k,1}` (`mem_jacobiCuspCoeffs_iff_plus`), so it has dimension `dim S_{2k−2}` (`finrank_plusCuspCoeffs`): Kohnen's count.
    - (b) Hecke on both sides, on coefficients: the Jacobi `T_p` (Eichler–Zagier Theorem 4.5) is Kohnen's `T_{p²}` on `h`, `c(p²D) + (−D/p)p^{k−2}c(D) + p^{2k−3}c(D/p²)`. The corpus has this formula in the Maass-lift work (`kohnenShift`, `KohnenTen`). Small.
    - (c) The Shimura correspondence: for a Hecke eigenform `h ∈ S⁺_{k−½}` there is `f ∈ S_{2k−2}` with the same eigenvalues. This needs a lift whose image is modular (Shimura's `S_D`, the Niwa–Shintani theta lift, or Zagier's kernel), which the count alone does not give. Open; the route needs the owner's view.
  - Modular forms of weight `k − 1/2` on `Γ₀(4)`, built on Tau Ceti's theta multiplier (`TauCeti/NumberTheory/ModularForms/JacobiTheta/Multiplier.lean`: `thetaAutomorphy`, its explicit formula and square law).
  - The theta decomposition of index-one Jacobi forms.
  - The map `J_{k,1} → M⁺_{k−1/2}`, `φ ↦ Σ c(N)q^N`.
  - Uses: G5 (dimension equality, every newform with Kohnen), BSD option D (ternary theta series in weight 3/2), HODGE-STATUS J (weight 3/2 for 37), W7.
  - Library listing, 4 Dec 2026:
    - `ls` of Tau Ceti `ModularForms/` (63 entries), `ThetaLift/` (the GRH theta-chain bounds, not Shimura) and `ThetaSeries/`;
    - a grep for `halfIntegral|HalfIntegral|half-integral|plusSpace|PlusSpace|shimuraLift|thetaMultiplier` over Mathlib, Tau Ceti and TauTrack;
    - an octo query ("modular forms of half-integral weight theta multiplier Gamma0(4)").
    - No type of half-integral-weight modular forms was found; the multiplier exists.
    - 5 Dec 2026, outside our dependencies: DeepMind's PaperLib has `HalfIntegralCuspForm` on `Γ₀(4N)` with a Fricke
      functional equation, and Eichler–Zagier's theta decomposition. It has no plus space, no Shimura map, no
      Waldspurger and no Yoshida lift. Its Gritsenko lift is on coefficients (`docs/PAPERLIB-SCAN-2026-12-05.md` §4).
- **P3 — the first non-lift (large).**
  - `dim S₂₀(Γ₂) = 3` and the non-lift's `λ(2)` as a theorem (SIEGEL-EIGEN-ROUTE: D, then C).
  - This gives the first degree-4 L-function in Lean.
- **P4 — later.**
  - Garrett's pullback in genus three, restricted to `ℍ³` (the analytic side of Gross–Kudla, for BSD option C2).
  - Paramodular forms (S59 (c)).

Not recommended now: further physics modelling in genus two, and genus three and four of the theta ladder (B6 is parked).

## 5. Out of date elsewhere

`S73-PLAN.md` lines 233–234 still say that `fjCoeff chiTen 2 = phiTen` is not formalised. It is now `Siegel/ThetaOneDerivative.lean`. That file belongs to the S73 session, so it is left as it is.
