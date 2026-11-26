# S51 sources (stage 0(b), 26 Nov 2026)

Grades: `[P]` the source's own text was read (by a fetch agent reporting the passage, or locally); `[S]` a later
source states it (named); `[Lean, TauCeti]` the statement is proved in TauCeti at the pin `522d48f`, and its Lean
statement was read here; `[not found]` no readable text was reached, so the claim stays `[memory]`; `[hand]` a step
derived here or by a reader, not stated in a source read. Three readers covered §§2–4 in parallel; their reports
are summarised, not copied.

## 1. Proved in TauCeti (read from the Lean statements)

- **The eta multiplier** `[Lean, TauCeti]`. `etaMultiplier γ` is the 24th root of unity with
  `η(γτ) = ε(γ)√(cτ + d)η(τ)` (`eta_smul`); its value by Dedekind sums for `c > 0` (`etaMultiplier_of_c_pos`:
  `exp(πi((a + d)/(12c) − s(d, c) − 1/4))`); its Kronecker-symbol form (`Kronecker.lean`).
- **Ligozat's criterion, the transformation half** `[Lean, TauCeti]` (`etaQuotient_slash_eq_smul`, docstring citing
  Ono, *The Web of Modularity*, Thm 1.64): if `Σ_{δ∣N} r_δ = 2k`, `24 ∣ Σ δ·r_δ` and `24 ∣ Σ (N/δ)·r_δ`, then
  `f ∣[k] γ = χ(d)·f` on `Γ₀(N)` with `χ(d) = (−1/d)^k·∏_δ (δ/d)^{r_δ}` (Kronecker symbols); `etaQuotientChar` is
  that character modulo `N`.
- **Ligozat's cusp-order formula, as an identity** `[Lean, TauCeti]` (`natCast_div_gcd_mul_etaQuotientOrder`):
  with `etaQuotientOrder N r c = Σ_δ gcd(δ, c)²·r_δ/(24δ)` and the width `w = N/gcd(N, d²)`, the product
  `w·etaQuotientOrder N r d` equals `(N/24)·Σ_δ gcd(d, δ)²·r_δ/(gcd(d, N/d)·d·δ)`. That `etaQuotientOrder` is the order
  at the cusp in the parameter `e(τ)` is proved (`orderAtInfty_etaQuotient_slash`); reading `w` times it as the order
  in the local parameter `e(τ/w)` is stated in TauCeti as an interpretation, not formalised.
- **2-descent** `[Lean, TauCeti]`: the `x − T` map with kernel `2E(K)` (`XSubT.lean`); the Selmer groups and their
  finiteness; `pow_rank_le_card_selmerGroup₂`; `two_mul_card_selmerGroup₂_le_card_selmerGroupA` for any finite set
  `S` of places outside which the coefficients are integral and `v(disc f) ≤ 1`; `pow_rank_add_one_le_prod` when
  `S = ∅` (`RankBound.lean`).
- **An exact rank** `[Lean, TauCeti]`: `y² = x³ − x + 1` has `E(ℚ) ≅ ℤ`
  (`nonempty_addEquiv_int_point_curveX3SubXAddOne`), from the cubic field of discriminant `−23` (unit rank 1, class
  number 1); provenance Stoll's `EllipticCurves` project (Apache-2.0).
- **The level-`N` functional equation** `[Lean, TauCeti]` (`CuspForm.frickeCompletedL_functional_equation`):
  `Λ_N(k − s, f) = i^k·Λ_N(s, g)` for a Fricke companion `g = (√N)^{2−k}·(f ∣[k] W_N)`, with
  `Λ_N(s, f) = Mellin(t ↦ f(it/√N))(s)`.
- **The BSD statement** `[Lean, TauCeti]` (`WeierstrassCurve.BirchSwinnertonDyer`): for every continuation `F` of
  `L(E, s)` to an open set containing 1, the order of `F` at 1 is the rank, and (if `Ш` is finite)
  `F^{(r)}(1)/r! = bsdQuotient E`.

## 2. The BSD ladder

(Filled from the first reader's report.)

## 3. Tate and Hodge

- **Tate's conjecture on poles** `[S]`. Tate's own text (Purdue 1963; Harper & Row 1965, pp. 93–110) was not
  reached. Milne, *The Work of John Tate* (arXiv:1210.7459, §4.5): for `k` finitely generated, with `d` its
  transcendence degree, plus 1 in characteristic 0, `ζ_{2r}(V, s)` has a pole of order `dim A^r(V)` at `s = d + r`.
  Over a number field, in the untwisted normalisation: the pole of `L(H^{2k}, s)` is at `s = k + 1`, and its order is
  the rank of the cycles **defined over the base field**. Over a finite field the point is `s = k` (Milne,
  arXiv:0709.3040, Thm 1.5(d)). Li–Zhang (arXiv:2112.15164, Conj. 1.2) restate it for number fields. The conjecture
  is for all finitely generated fields, not only finite ones.
- **Tate 1966** `[P]` (Invent. Math. 2, 134–144). Main Theorem: over a finite field,
  `ℤ_ℓ ⊗ Hom_k(A′, A″) → Hom_G(T_ℓA′, T_ℓA″)` is bijective. In the proof of §3 Thm 3:
  `NS_k(X × Y) = NS_k(X) × NS_k(Y) × Hom_k(Alb X, Pic Y)`. Thm 4: for products of curves and abelian varieties,
  the rank of `NS_k` is the order of the pole of `ζ` at `s = 1`. For elliptic curves:
  **`NS(E × E′) ≅ ℤ ⊕ ℤ ⊕ Hom(E, E′)`**, everything over `k`. (The same over an algebraically closed field of
  characteristic 0: Rosen–Shnidman, arXiv:1402.2233, Prop. 2.3, `[P]`.)
- **Faltings 1983** `[P]` (Invent. Math. 73, 349–366; the scan's text). §5 Satz 3 (semisimplicity), Satz 4
  (`End_K(A) ⊗ ℤ_ℓ ≅ End_π(T_ℓA)`), Korollar 1 (`Hom_K(A₁, A₂) ⊗ ℤ_ℓ ≅ Hom_π(T_ℓA₁, T_ℓA₂)`), Korollar 2 (isogenous
  iff the local `L`-factors agree), for `K` a number field. The statement for divisors is not in Faltings; it follows
  by Tate's 1966 argument (§3, Thm 3 and 4), which is the citation for "hence divisors".
- **Rankin–Selberg** `[S]` (Rankin 1939, Selberg 1940 and Iwaniec–Kowalski were not reached). The pole: Akbary's IPM
  lecture notes (2006), Thm 78, attributed to Rankin: `L(f × g, s)` has a simple pole at the edge with residue
  proportional to `⟨f, g⟩`, and none if `⟨f, g⟩ = 0`; in the arithmetic normalisation and weight 2 the edge is
  `s = 2`. The prime number theorem for `Σ a_p(f)a_p(g)`: Liu–Ye, Pure Appl. Math. Q. 3 (2007), 481–497, as stated by
  Gillespie–Ji (arXiv:0910.3660, Thm 1.1). **Citation corrected**: Liu–Wang–Ye 2005 (manuscripta math. 118) proves
  Selberg orthogonality (a `1/p`-weighted average), by its abstract; it is not the prime number theorem.
- **The CM factorisation** `[S]` for `Sym²` (Martin–Watkins, arXiv:math/0604095, §3.5 (5):
  `L(Sym²E, s) = L(ψ², s − 1)·L(θ_K, s − 1)`, `ψ` unitary), `[hand]` for the step to
  `L(E ⊗ E, s) = ζ(s − 1)·L(χ_K, s − 1)·L(ψ², s)` (`ψ` arithmetic, up to finitely many Euler factors).
- **Averages** `[S]` over `ℚ` (Martin–Watkins §4.1: the average of `a_p²/p` is 1 in both the Sato–Tate and the CM
  case); `[hand]` for the value 2 over `K` in the CM case. **Wording corrected**: "1 for `E = E′`" is "1 for `E`,
  `E′` isogenous over `ℚ`".
- **Hodge for products of elliptic curves** `[P]` for Gordon's survey (**arXiv:alg-geom/9709030**; the number
  9709025 in our notes was wrong) and for Imai (Kodai 27 (1976), §2: `Hg(E₁ × … × E_n) = ∏Hg(E_i)` for pairwise
  non-isogenous curves, in the three cases all CM, none CM, mixed); `[S]`, through Gordon §3, for Murasaki 1969
  (Hodge classes on `Eⁿ` are generated by divisors, in all degrees) and Murty 1990 (Progr. Math. 91, 141–158: the
  Hodge ring of any `E₁^{n₁} × … × E_r^{n_r}` is generated by divisors). Tate first checked `Eⁿ` and did not publish
  a proof. **Attribution corrected**: Gordon credits Tankeev with simple abelian varieties, not with products of
  elliptic curves; the general Hodge conjecture for such products is Abdulali's (Gordon 10.4.4).
- **Dimension counts**. Non-CM `[S]`: Milne, *The Work of John Tate* §4.5, reports Tate's count
  `rank A^i(A^m) = C(m, i)² − C(m, i − 1)·C(m, i + 1)` for `A` over `ℚ` without CM; at `i = 2` it is
  `m²(m² − 1)/12 = dim S_{(2,2)}(ℂ^m)`. CM `[hand]`: `K¹` acts by `z`, `z̄` on the two eigenlines of `H¹ ⊗ ℂ`
  (Gordon §3), so the invariants of `H^{2k} = ⊕_{a+b=2k} Λ^a ⊗ Λ^b` are `a = b = k`, of dimension `C(n, k)²`; no
  source was found stating the count.
- **Carlson's formula** `[S]` (the Angers paper was not reached): Carlson–Hain, Astérisque 179–180 (1989), (2.1):
  `Ext¹(B, A) ≅ Hom_ℂ(B, A)/(Hom_ℚ(B, A) + Hom_F(B, A))` for rational mixed Hodge structures; integrally, through
  Hain (arXiv:math/0109204, §10.2): `J^p(X) = Ext¹(ℤ, H^{2p−1}(X; ℤ(p)))` for torsion-free lattices.
- **The cycle-class sequence** `[P]` (Esnault–Viehweg, "Deligne–Beilinson cohomology", §7): (7.9)
  `0 → J^p(Y) → H^{2p}_D(Y, ℤ(p)) → Hg^p(Y) → 0` for `Y` complete; Cor. 7.7, the cycle map to `H^{2p}_D` is a ring
  map; Thm 7.11, on homologically trivial cycles it is the Abel–Jacobi map. They credit El Zein–Zucker (1984) and
  Beilinson (1985). The Bloch citations in our notes were not checked and may be misdated: `[memory]`.

## 4. Special cycles, eta quotients, M₂₄

- **Gross–Kudla** `[P]` (Compositio Math. 81 (1992), 143–209). Setting: `N > 1` squarefree; `f`, `g`, `h` weight-2
  newforms **all of level `N`**; sign `ε = −∏ε_p`, `ε_p = −a_p(f)a_p(g)a_p(h)`. When `ε = −1`, the curve `X` is the
  **Shimura curve** of the indefinite quaternion algebra ramified exactly at the `p ∣ N` with `ε_p = −1`; it is
  `X₀(N)` only when every `ε_p = +1`. Conjecture 13.2: `L′(F, 2) = (F, F)/(2πN·2^t)·⟨Δ_F, Δ_F⟩` (Beilinson–Bloch
  height of the `F`-component of the modified diagonal; `t` the number of primes dividing `N`).
- **Gross–Schoen** `[P]` (Ann. Inst. Fourier 45 (1995), 649–679). **Title corrected**: "The modified diagonal cycle
  on the triple product of a pointed curve". (0.1): `Δ_e = Δ₁₂₃ − Δ₁₂ − Δ₁₃ − Δ₂₃ + Δ₁ + Δ₂ + Δ₃`; Prop. 3.1:
  homologous to zero.
- **Yuan–Zhang–Zhang on triple products** `[P]` (the two versions on S. Zhang's page; not on arXiv, and not
  published: Lilienfeldt, arXiv:2111.14727, §1, `[S]`). The 2023 version proves the height identity for Hilbert
  modular forms of parallel weight 2 when the representation is unramified everywhere, and in general up to
  `Σ c_p·log p` over the ramified primes, `c_p` algebraic. Over `ℚ` a newform of level `N` is ramified at `p ∣ N`.
  **Wording corrected**: not "YZZ prove Gross–Kudla"; "YZZ (preprint, 2023) prove a totally real generalisation in
  the everywhere unramified case, and in general up to algebraic multiples of `log p` at ramified primes".
- **Yun–Zhang** `[P]` (Ann. of Math. 186 (2017), 767–911, Thm 1.2 and 1.6). Function fields of characteristic
  `> 2`; an étale double cover; `π` everywhere unramified for `PGL₂`; **every even `r ≥ 0`**:
  `|ω_X|·𝓛^{(r)}(π_{F′}, 1/2)/(2(log q)^r)` is the self-intersection of the `π`-part of the Heegner–Drinfeld cycle
  on the moduli of shtukas with `r` legs. `r = 0` is Waldspurger's formula.
- **Darmon's points** `[P]` (Ann. of Math. 154 (2001), 589–639, the author's 2007 revision). `N = pM`, `K` real
  quadratic, `p` inert, the primes of `M` split: Conjecture 7 (the points are global, over narrow ring class
  fields). Bertolini–Darmon (Ann. of Math. 170 (2009), Thm 1) `[P]`: with two primes of multiplicative reduction
  and a sign condition, the genus-character combinations are global points over the genus field, of infinite order
  iff `L′(E/K, χ, 1) ≠ 0`. Rationality over ring class fields in general stays conjectural.
- **Rank 2 over `ℚ`** `[P]` for the pieces, none for the sentence in our notes. Heegner points are torsion in
  analytic rank `> 1` (Darmon–Rotger, "Elliptic curves of rank two and generalised Kato classes", abstract; MSRI
  Publ. 49, preface). Darmon–Rotger conjecture that generalised Kato classes (`p`-adic classes from diagonal
  cycles) give canonical Selmer classes in analytic rank 2; first cases of non-vanishing: Castella–Hsieh,
  arXiv:1809.09066. No `E/ℚ` of rank `≥ 2` is known to have finite `Ш` (C. Li's survey). **Wording corrected**: not
  "Euler systems stop at analytic rank 1"; "no construction of two independent rational points from special points
  or cycles is known for `E/ℚ` of rank 2; Heegner points are torsion there, and the rank-2 analogues (generalised
  Kato classes) are `p`-adic Selmer classes whose link to points is conjectural".
- **Rouse–Webb** `[P]` (arXiv:1311.1460v3; the Adv. Math. 272 reference not verified). Thm 1: exactly 121 levels
  `N ≤ 500` have the graded ring of modular forms generated by eta quotients; in its proof, **no prime level has
  `M₂` spanned by eta quotients**. Thm 2: for fixed weight only finitely many spaces are spanned. Lemma 12: eta
  quotients of weight `k` on `Γ₀(N)`, even weakly holomorphic, exist only for `k` divisible by 12, 6, 4 or 2,
  according to the elliptic points; its proof gives `η(z)²η(pz)² ∈ M₂` for `p ≡ 11 (mod 12)` (so 11 and 23).
  Applied here `[hand]`: `37 ≡ 1 (mod 12)`, so level-37 eta quotients exist only in weights divisible by 12 (our
  check `a + 37b ≡ 4 + 12b ≢ 0 (mod 24)` agrees); at 389, only in weights divisible by 4; at 23 the only weight-2
  eta quotient is `η(z)²η(23z)²`, so `S₂(Γ₀(23))` (dimension 2) is not spanned.
- **Ligozat** `[P]` (Mém. SMF 43 (1975), 5–80). Prop. 3.1.1: the weight-2 criterion (`r_δ ≥ 0`, the two sums
  `≡ 0 (mod 24)`, `Σr_δ = 4`, `∏(N/δ)^{r_δ}` a square ⇒ a cusp form); its table gives `η(z)²η(11z)²` at 11. Prop.
  3.2.8: the cusp-order formula, as we state it. **Attribution corrected**: the general weight-`k` criterion with
  the character `((−1)^k·∏δ^{r_δ}/d)` is Newman's (Proc. LMS 1957, 1959) and Gordon–Hughes's (Contemp. Math. 143,
  1993), `[S]` (Savitt, arXiv:2507.16225, Thm 1.1; Banerjee–Kane, arXiv:2508.20573). Ono's Thm 1.64 (TauCeti's
  citation) was not read.
- **`M₂₄`** `[S]` (Contemp. Math. 45 was not reached). Dummit–Kisilevsky–McKay: exactly 30 multiplicative eta
  products, indexed by partitions of 24, among them `[11², 1²]` (weight 2, level 11, trivial character); by
  He–McKay, arXiv:1308.5233, §2. Mason: the eta product of each `M₂₄` cycle shape has Fourier coefficients that are
  virtual characters of `M₂₄`; all 21 cycle shapes are among the 30; by Cheng, arXiv:1005.5415, §3. Which result is
  in which paper was not checked against the originals.

## 5. Regrading of the plan (`docs/S51-PLAN.md`)

(Filled last.)
