# Literature: the corpus's two routes to `a_p(E) = a_p(f)` for explicit curves (8 Dec 2026)

This note records where the corpus's two per-curve routes to Eichler–Shimura (STRUCTURES 1.170, 1.177, 1.184,
1.190) sit in the literature and in the Lean ecosystem. The search was a web and code search on 8 Dec 2026. Sources
read in full are marked *read*; the others are described from citing papers.

## Route 1: an explicit `q`-parametrization and Honda's formal-group theorem (1.184, 1.190)

The corpus proves `a_p(E) = a_p(f)` from power series `A, B, h` over `ℤ_p` with `x = A/q²` a formal point,
`dx/(2y + a₃) = h dq`, and the Hecke relations for `h`, read as Hazewinkel's functional equation. It applies this to
37a1 (Mazur–Swinnerton-Dyer's parametrization in theta series of the level-37 lattices), to 11a1 (Fricke's
functions), and to 389a1 (theta series of 14 of the 22 quaternary lattices at level 389, given `Coeffs389`).

*Update (14 Dec 2026): `Coeffs389` is proved (`BSDLadder/Coeffs389/Proof.lean`), so 389a1 is unconditional; the same route now covers 37b1 and 43a1 (`docs/STRUCTURES.md` 1.255, 1.257, 1.258).*


- **The mechanism is classical.**
  - Honda, *Formal groups and zeta functions*, Osaka J. Math. 5 (1968) 199–213, doi:10.18910/8997 (*read*).
    Theorem 3: the formal group with logarithm `Σ aₙxⁿ/n` built from `(1 − a p^{−s} + p^{1−2s})^{−1}`, `p ∤ a`,
    has reduction whose `p`-power Frobenius satisfies `X² − aX + p = 0`; Theorem 2 classifies these groups. The
    introduction attributes the formal-group statement for curves parametrized by modular functions to Eichler and
    Shimura. Honda (1970) removes `p ∤ a` through types.
  - Hazewinkel, Astérisque 63 (1979) §4 (*read*), and *Formal groups and applications* §33: the converse direction,
    the Atkin–Swinnerton-Dyer congruences from Honda–Hill's isomorphism.
- **Closest match.** E. Nart, Compositio Math. 85 (1993) 109–119,
  numdam.org/item?id=CM_1993__85_1_109_0 (*read*, §3). For odd squarefree `N`, a nonzero homomorphism over `ℤ` from the formal completion of the
  Néron model of `J₀(N)^new` to the formal group of `E` forces `L(E, s) = L(f, s)`, by the Honda–Hazewinkel
  functional-equation lemma with Hecke matrices. The corpus's step is the same lemma; the difference is that the
  corpus compares with an explicit curve parametrized in `q`, not with `J₀(N)^new` abstractly.
- **What the route adds.** Once a geometric parametrization `X₀(N) → E` is known, `a_p(E) = a_p(f)` also follows from
  Eichler–Shimura for `J₀(N)` and isogeny invariance. The corpus's route avoids that step: the parametrization
  enters only as power-series identities checked by Sturm's bound.
- **389a1 by quaternary theta series: not found.** Neighbours: Eichler (1954, 1955) and Pizer (1980), theta series of
  maximal orders; Gross (1987), worked examples at 11 and 37; Mestre (1986), *La méthode des graphes* (not opened);
  Wang, arXiv:2509.14747, an explicit 389a1 parametrization through a modular polynomial and `q`-expansions, with no
  quaternions. No source writing the coordinates `x`, `y` of a parametrization through quaternary theta series, at
  any level, was found.

## Route 2: the Cartier operator at `q⁰`, bounds and the Eisenstein congruence (1.177)

- **The Cartier step is classical.** Katz, *p-adic properties of modular schemes and modular forms*, LNM 350 (1973)
  (*read*, Lemmas 3.6.1 and A3.3.3): the coefficient `a_{p−1}` of the invariant differential in a formal parameter is
  the Hasse invariant, and the Cartier operator acts as `T_p` on `q`-expansions of mod-`p` cusp forms. Honda (1968),
  Corollary 3, gives `a_p mod p` from the formal group in the same way.
- **The combination was not found.** Turning a congruence mod `p` into an equality with Hasse's bound is common in
  point counting. The corpus's version for 11a1 uses `|a(p)| ≤ p + 1` from `a(n) = O(n)` and Mazur's Eisenstein
  congruence mod 5 (Mazur 1977). The search for this exact argument was thin.

## Formal libraries

- **Mathlib** (pin of 19 Nov 2026): one-dimensional formal group laws only, with no logarithm, Honda theorem, Hasse
  invariant of elliptic curves or Cartier operator. Zou's thesis develops the formal logarithm and Lubin–Tate theory
  in a separate repository (florisvandoorn.com/theses/WenrongZou.pdf).
- **TauCeti** (pin 0ebf08e): elliptic-curve formal groups; `WorkedExamples.lean` defines 11a1 and 37a1; a level-one
  `EichlerShimura` file is the period-polynomial isomorphism, not the congruence relation. No Honda theorem or Cartier
  operator.
- **anthropics/fermats-last-theorem** (Apache-2.0, AI-written Lean, last push 24 Sep 2026): the closest formal work.
  It has the Eichler–Shimura congruence at general level in the form the FLT proof needs; the Cartier operator as
  `U_p` on `q`-expansions (`ModularCurve.coeff_qExpansionDiffAlong_cartier_pow`); a Hasse invariant for Weierstrass
  curves; `η(z)²η(11z)²` as a cusp form on `Γ₀(11)` with its Fricke transformation. A code search found no statement
  that a specific curve is modular.
- **Imperial FLT** (Buzzard): nothing on specific curves. **DeepMind formal-papers**: congruence-relation statements
  for Shimura varieties. **Isabelle** (Eberl–Li–Paulson, ITP 2026): modular-form foundations, no Hecke theory.
  Coq/HOL: none found.

## Not opened or not read

Cartier's ICM 1970 talk; Mestre (1986); Hill (1971); Katz (1981); Ditters (1975/76); Atkin–Swinnerton-Dyer (1971);
Stienstra–Beukers (1985); Hazewinkel's book; Serre's Bourbaki 416. The FLT repository was read at the level of
statements and its write-up.
