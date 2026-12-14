# Roadmap: Yoshida lifts, definite-quaternion Böcherer formulas, and Tunnell's congruent-number criterion

**Summary.** Let $B$ be a definite quaternion algebra over $\mathbb{Q}$ of squarefree discriminant $D$ (ramified at an odd number of primes and at $\infty$), and let $R \subset B$ be an Eichler order of level $M$ coprime to $D$ or a Pizer order of reduced discriminant $N = p^{2r+1} M$ ($p \mid D$, $p \nmid M$, $r \ge 1$). The connecting ideals $I_j I_i^{-1}$ between the right ideal classes of $R$ carry positive-definite even quaternary norm lattices whose degree-two Siegel theta series combine into **Yoshida's lift** $Y_k(f, g)$: given a pair of algebraic modular forms $(f, g)$ on $B^\times$ corresponding to classical weight-$(2k - 2)$ and weight-$2$ forms of level dividing $N$ ($k \ge 2$), $Y_k(f, g)$ is a scalar-valued Siegel modular form of degree two and weight $k$ on $\Gamma_0^{(2)}(N)$ (built with pluriharmonic polynomials of degree $k - 2$ in the $2 \times 2$ minors for $k \ge 3$, and constant polynomial for $k = 2$). This roadmap builds the complete definite-quaternion Yoshida–Böcherer–Tunnell theory: Pizer orders and their mass, optimal embedding, and Brandt-Hecke theory; the construction, Siegel $\Phi$-cuspidality, and Atkin–Lehner nonvanishing criteria for $Y_k(f, g)$; good-prime Hecke equivariance and the spinor $L$-function factorization $L(s, Y_k(f, g), \mathrm{spin}) = L(s, f) \, L(s - k + 2, g)$; Gross's definite-quaternion central-value formula at prime and composite Pizer levels together with its comparison to Waldspurger's period formula; Böcherer–Schulze-Pillot's theorem establishing Böcherer's conjecture (both untwisted and twisted by class-group characters of $\mathrm{Cl}(D)$) for all Yoshida lifts; the general Klein-quadric ($\Lambda^2 \mathbb{Z}^4 \cong \mathbb{Z}^6$) orbital vanishing criterion for rank-four lattices and its level-$37$ dichotomy; and, as the culminating arithmetic application, Birch–Stephens's exact conductors, functional equations, and root numbers for all squarefree congruent-number elliptic curves $E_n : y^2 = x^3 - n^2 x$ together with Tunnell's unconditional central $L$-value ratios and conditional BSD congruent-number criterion across all odd and even squarefree $n \ge 1$.

The roadmap builds directly on five neighboring Tau Ceti areas and feeds two others. From `SiegelModularForms` it consumes degree-two Siegel modular forms on congruence subgroups, Siegel's $\Phi$-operator, lattice and pluriharmonic Siegel theta series, congruence Hecke operators, and spinor $L$-functions, directly answering that roadmap's scope boundary leaving Yoshida lifts and Böcherer's conjecture to a dedicated successor. From `QuaternionArithmetic` and `QuaternionicModularForms` it consumes definite quaternion algebras, Eichler orders, Brandt matrices, and higher-weight algebraic modular forms with their stabilizer-weighted pairings and Jacquet–Langlands transfer. From `GrossZagierAndArithmeticHeights` and `HalfIntegralWeightModularForms` it consumes the weight-two Rankin–Selberg central-value kernel, the adelic Waldspurger period formula, and the half-integral weight Waldspurger theorem. Downstream, its Birch–Stephens root-number theorem for all squarefree $E_n$ supplies the exact root-number table consumed by `CMRankZeroConverse`, while its Pizer-order and Klein-quadric infrastructure is reusable across algebraic modular forms and integral quaternary lattices.

The build proceeds in six sequential layers:

- **Layer 0** constructs quaternary norm lattices of definite quaternion ideals, Pizer orders of reduced discriminant $p^{2r+1} M$ (including the explicit level-$32$ pair $R_1, R_2 \subset B_{2,\infty}$ of index $16$ in the Hurwitz maximal order and the level-$37$ maximal-order classes in $B_{37,\infty}$), their mass and optimal-embedding formulas, and Brandt–Hecke pairings with Jacquet–Langlands realization.
- **Layer 1** constructs degree-$g$ Siegel theta series of connecting ideals, the weight-$2$ and higher-weight pluriharmonic Yoshida lifts $Y_k(f, g)$, Siegel $\Phi$-cuspidality, the principal-matrix embedding formula, and the Atkin–Lehner parity and nonvanishing criteria.
- **Layer 2** establishes good-prime Hecke equivariance of $Y_k(f, g)$ for $T(p)$ and $T_1(p^2)$ on $\Gamma_0^{(2)}(N)$, derives its Satake parameters, and proves the spinor $L$-function factorization $L^N(s, Y_k(f, g), \mathrm{spin}) = L^N(s, f) \, L^N(s - k + 2, g)$ with meromorphic continuation and functional equation.
- **Layer 3** builds Gross's height pairing and class-refined embedding vectors $e_{D, A}$, proves Rankin–Selberg unfolding at $s = 1$ with local Chinese-remainder trace factorization at composite and Pizer levels, proves Gross's central-value formula, and compares it with both adelic and half-integral weight Waldspurger formulas.
- **Layer 4** defines the class-group Bessel averages $B(F, D, \Lambda)$ over $\mathrm{Cl}(D)$, proves Böcherer–Schulze-Pillot's representation-number factorization and Böcherer's conjecture (untwisted and class-character twisted) for Yoshida lifts, proves the general Klein-quadric ($\Lambda^2 \mathbb{Z}^4 \cong \mathbb{Z}^6$) orbital vanishing criterion, and establishes the level-$37$ orbital Böcherer dichotomy.
- **Layer 5** develops the congruent-number curves $E_n$, proves Fermat's descent and unconditional rank-$0$ BSD for $E_1$, proves Birch–Stephens's exact conductors, functional equations, and root numbers for all squarefree $n$, proves Tunnell's central $L$-value ratios for all odd and even squarefree $n$, connects the $n \equiv 3 \pmod 8$ branch to the level-$32$ Yoshida lift, and proves Tunnell's unconditional necessary condition and conditional BSD congruent-number equivalence.

---

## Conventions

Pin these normalizations once; unit-count factors of $2$, half-integral versus even-integral $2 \times 2$ matrices, the sign of binary discriminants, the shift in the spinor $L$-function, and the two normalizations of the real period of $E_1$ are each classical sources of silent error.

| Object | Convention |
|---|---|
| Definite quaternion algebra $B$ | Symbol algebra $B = \mathbb{H}[\mathbb{Q}, a, b]$ with $a, b \in \mathbb{Q}_{<0}$, discriminant $D = \prod_{p \in \mathrm{Ram}_f(B)} p$ squarefree with an odd number of prime factors. Reduced trace $\mathrm{trd}(x) = x + \bar{x}$ and reduced norm $\mathrm{nrd}(x) = x \bar{x}$ (`QuaternionAlgebra.normForm`), positive definite on $B \otimes_{\mathbb{Q}} \mathbb{R} \cong \mathbb{H}$. |
| Orders, Eichler and Pizer levels | An Eichler order $R \subset B$ has reduced discriminant $N = D M$ with $\gcd(D, M) = 1$. A **Pizer order** of level $(p^{2r+1}, M)$ ($p \mid D$, $p \nmid M$, $r \ge 1$) has $R_p = \mathcal{O}_{K_p} + \mathfrak{P}_p^{2r} = \mathcal{O}_{K_p} + p^r \mathcal{O}_p$ at $p$ (where $K_p/\mathbb{Q}_p$ is the unramified quadratic extension inside $B_p$ and $\mathcal{O}_p$ is the unique maximal order), maximal at all other $q \mid D$, and Eichler of level $q^{\mathrm{ord}_q(M)}$ at $q \mid M$; its reduced discriminant is $N = D p^{2r} M$ (so $N = p^{2r+1} M$ when $D = p$). |
| Right ideal classes and unit counts | Let $I_1, \dots, I_h$ be representatives of the right ideal class set $\mathrm{Cl}(R)$ of invertible right $R$-ideals, with left orders $O_i = O_L(I_i)$. Write $e_i := \# O_i^\times$ for the **full** unit count (including $\pm 1$) and $w_i := \# O_i^\times / 2 = e_i / 2$ for the half unit count used in `QuaternionArithmetic` Layer 7. Every formula carrying $e_i$ versus $w_i$ states which count it uses. |
| Connecting-ideal quaternary lattices | For invertible right $R$-ideals $I, J$, the connecting lattice $L(I, J) := J I^{-1}$ carries the positive-definite quadratic form $q_{I,J}(x) := \mathrm{nrd}(x) / \mathrm{nrd}(J I^{-1})$ and associated **even** integral bilinear form $B_{I,J}(x, y) := \mathrm{trd}(x \bar{y}) / \mathrm{nrd}(J I^{-1})$, so $B_{I,J}(x, x) = 2 q_{I,J}(x) \in 2\mathbb{Z}$. In any $\mathbb{Z}$-basis of $L(I, J)$, the Gram matrix $G = (B_{I,J}(v_r, v_s))$ is symmetric positive-definite even integral with $\det G = N^2$ and level dividing $N$ (equal to $N$ for Eichler and Pizer orders). |
| Brandt inner product and algebraic forms | For $k = 2$, $M_0(R)$ is the space of $\mathbb{C}$-valued functions on $\mathrm{Cl}(R)$ with stabilizer-weighted Hermitian inner product $\langle f, g \rangle_R := \sum_{i=1}^h f(I_i) \overline{g(I_i)} / e_i$ (linear in the first slot, conjugate-linear in the second; compare `QuaternionicModularForms` §3.5 where $\langle \cdot, \cdot \rangle_U$ is conjugate-linear in the first slot). The Brandt operator $(A(n) f)(I_i) = \sum_{j=1}^h T(n)_{ji} f(I_j)$ is the transpose of `QuaternionArithmetic` §7.1's divisor matrix $T(n)$. For $k \ge 2$, $M_{2k-4}(R)$ is the space of algebraic modular forms on $B^\times \backslash B_{\mathbb{A}_f}^\times / \widehat{R}^\times$ valued in $V_{2k-4} = \mathrm{Sym}^{2k-4}(\mathbb{C}^2)$ (`QuaternionicModularForms` §2.5), corresponding to classical modular forms of even weight $2k - 2$. |
| Siegel upper half-space and $2 \times 2$ matrices | $\mathbb{H}_g = \{ Z \in M_g(\mathbb{C}) : Z^\mathsf{T} = Z,\; \mathrm{Im}\, Z > 0 \}$ (`TauCeti.SiegelUpperHalfSpace g`, compared with `SiegelModularForms` §0.3's $\mathbb{H}[g]$). A half-integral matrix $T = \bigl(\begin{smallmatrix} n & r/2 \\ r/2 & m \end{smallmatrix}\bigr)$ corresponds to the **even integral** symmetric matrix $2T = \bigl(\begin{smallmatrix} 2n & r \\ r & 2m \end{smallmatrix}\bigr)$ and the binary quadratic form $Q_T(x, y) = n x^2 + r x y + m y^2$. Its **discriminant** is $D(T) := r^2 - 4 n m = -\det(2T) < 0$ (matching `TauCeti.BinaryQuadraticForm.discrim`, and the negative of `SiegelModularForms`'s positive determinant $\det(2T) = 4nm - r^2$). |
| Principal reduced matrix | For $D < 0$ with $D \equiv 0, 1 \pmod 4$, let $b = |D| \bmod 2 \in \{0, 1\}$; the principal reduced even $2 \times 2$ matrix is $2 T_{\mathrm{prin}}(D) := \bigl(\begin{smallmatrix} 2 & b \\ b & (|D| + b^2)/2 \end{smallmatrix}\bigr)$, corresponding to the principal form $x^2 + b xy + \frac{|D| + b^2}{4} y^2$ of discriminant $D$. |
| Degree-$g$ Siegel theta series | For a positive-definite even rank-$m$ lattice $L$ with bilinear form $B$ (Gram matrix $G$), $\Theta_L^{(g)}(Z) := \sum_{v \in L^g} \exp(\pi i \, \mathrm{tr}(\mathrm{Gram}(v) Z))$ (`SiegelModularForms` §5.1), where $\mathrm{Gram}(v)_{rs} = B(v_r, v_s)$. Its Fourier coefficient at half-integral $T \ge 0$ is $r_L^{(g)}(2T) := \#\{v \in L^g : \mathrm{Gram}(v) = 2T\}$ (so $\Theta_L^{(g)}(Z) = \sum_{T \ge 0} r_L^{(g)}(2T) e(\mathrm{tr}(T Z))$ with $e(x) = \exp(2\pi i x)$). |
| Pluriharmonic polynomials and Yoshida lift | For scalar Siegel weight $k \ge 2$ (setting $\nu := k - 2 \ge 0$), a pluriharmonic polynomial $P : (B \otimes \mathbb{R})^2 \to \mathbb{C}$ of scalar weight $\det^\nu$ satisfies $\sum_{t=1}^4 \partial^2 P / (\partial X_{ti} \partial X_{tj}) = 0$ ($1 \le i, j \le 2$) and $P(X A) = \det(A)^\nu P(X)$ for $A \in \mathrm{GL}_2(\mathbb{C})$ (`SiegelModularForms` §5.3). For $f \in M_{2k-4}(R)$ and $g \in M_0(R)$, the Yoshida lift is $Y_k(f, g) \in M_k(\Gamma_0^{(2)}(N))$, bilinear in $(f, g)$ with no conjugation; at $k = 2$, $Y_2(f, g)(Z) = \sum_{i,j=1}^h \frac{f(I_i) g(I_j)}{e_i e_j} \Theta_{I_j I_i^{-1}}^{(2)}(Z)$. |
| Spinor $L$-function normalization | Arithmetic normalization of `SiegelModularForms` §§8.1–8.2: for a scalar weight-$k$ degree-$2$ eigenform $F$, motivic weight $w = 2k - 3$, center $s = k - 1$, functional equation $s \leftrightarrow 2k - 2 - s$, and quartic Euler factor $Q_p(F, X) = 1 - \lambda(p) X + (\lambda(p)^2 - \lambda(p^2) - p^{2k-4}) X^2 - \lambda(p) p^{2k-3} X^3 + p^{4k-6} X^4$. For $Y_k(f, g)$ with $f$ of weight $2k - 2$ and $g$ of weight $2$, $L^N(s, Y_k(f, g), \mathrm{spin}) = L^N(s, f) \, L^N(s - k + 2, g)$. |
| Petersson and Bessel normalizations | Degree-one Petersson inner product $\langle f, f \rangle_{\Gamma_0(N)} := \int_{\Gamma_0(N) \backslash \mathbb{H}} |f(z)|^2 y^{2k-2} \frac{dx \, dy}{y^2}$ (unnormalized by index). For fundamental $D < 0$, $u_D := \# \mathcal{O}_D^\times / 2 \in \{1, 2, 3\}$, $w(D) := \# \mathrm{Aut}_{\mathrm{SL}_2(\mathbb{Z})}(T) = 2 u_D \in \{2, 4, 6\}$, and for a character $\Lambda : \mathrm{Cl}(D) \to \mathbb{C}^\times$, $B(F, D, \Lambda) := \sum_{[T] \in \mathrm{Cl}(D)} \frac{\Lambda([T])}{w(D)} a(F; T)$. The full Gauss-reduced even-matrix set $\mathcal{R}_{\mathrm{even}}(D)$ counts both primitive and imprimitive positive-definite even $2 \times 2$ matrices of discriminant $D < 0$ (matching `TauCeti.reducedForms D.natAbs`). |
| Kronecker character and congruent-number curves | For discriminant $D \equiv 0, 1 \pmod 4$, $\chi_D(n) = (D / n)$ is `TauCeti.kroneckerSym D n` (`TauCeti.kroneckerChar`). For $n \ge 1$, $E_n : y^2 = x^3 - n^2 x$ (`WeierstrassCurve.shortCurve (-(n : ℚ)^2) 0`), with conductor $N(E_n) = 32 n^2$ for odd squarefree $n$ and $N(E_n) = 16 n^2 = 64(n/2)^2$ for even squarefree $n$. The identity-component real period of $E_1$ is $\omega_1 := \int_1^\infty \frac{dx}{\sqrt{x^3 - x}} = \frac{\Gamma(1/4)^2}{2\sqrt{2\pi}} \approx 2.622057554$, so $L(E_1, 1) = \omega_1 / 4 \approx 0.655514389$ (the full real period of $E_1(\mathbb{R})$ is $2 \omega_1$, since $c_\infty(E_1) = 2$). |

---

## Layer 0: Definite quaternary norm lattices, Pizer orders, and Brandt modules

This layer extends the Eichler-order and Brandt-matrix arithmetic of `QuaternionArithmetic` to non-squarefree Pizer orders of reduced discriminant $p^{2r+1} M$, builds the connecting-ideal quaternary lattices in the real-lattice model of `ThetaSeries`, and supplies the concrete level-$32$ and level-$37$ orders together with higher-weight Brandt–Hecke spaces.

### 0.1 Quaternary norm lattices of definite quaternion ideals

Let $B = \mathbb{H}[\mathbb{Q}, a, b]$ ($a, b < 0$) be a definite quaternion algebra of squarefree discriminant $D$, $R \subset B$ a $\mathbb{Z}$-order of reduced discriminant $N = \mathrm{discrd}(R)$, and $I, J \subset B$ invertible right $R$-ideals (`QuaternionArithmetic` §§1.12, 3.1). Define the connecting lattice $L(I, J) := J I^{-1}$ equipped with the positive-definite quadratic form $q_{I,J}(x) := \mathrm{nrd}(x) / \mathrm{nrd}(J I^{-1})$ and its even integral bilinear form $B_{I,J}(x, y) := \mathrm{trd}(x \bar{y}) / \mathrm{nrd}(J I^{-1})$, together with its realization in the real Euclidean model `TauCeti.IntegralLattice.realModel` (`ThetaSeries` §2.4). Prove:

- **Integrality, evenness, determinant, and level.** $L(I, J)$ is a positive-definite even integral lattice of rank $4$, with Gram determinant $\det L(I, J) = N^2$ (using the trace-discriminant identity $\mathrm{disc}(R) = N^2$ of `QuaternionArithmetic` §§1.3–1.5 and local principality of $I, J$), level $\ell(L(I, J)) \mid N$ (with exact equality $\ell(L(I, J)) = N$ whenever $R$ is an Eichler or Pizer order), and trivial discriminant character $\chi_{L(I,J)} = 1$ (since $\mathrm{rank} = 4 \equiv 0 \pmod 4$ and $\det L(I, J) = N^2$ is a square).
- **Conjugation isometry.** The map $x \mapsto \frac{\mathrm{nrd}(I)}{\mathrm{nrd}(J)} \bar{x}$ is an isometry $L(I, J) \xrightarrow{\sim} L(J, I)$ (so $r_{L(I, J)}^{(g)}(2T) = r_{L(J, I)}^{(g)}(2T)$ for every degree $g \ge 0$ and every half-integral $T$).
- **Norm-one diagonal lemma and principal-matrix embedding formula.** For right ideal class representatives $I_1, \dots, I_h$ of $\mathrm{Cl}(R)$ with left orders $O_i = O_L(I_i)$ and unit counts $e_i = \# O_i^\times$:
  1. $r_{L(I_i, I_j)}^{(1)}(2) = e_i$ if $i = j$ and $0$ if $i \ne j$ (an element $x \in I_j I_i^{-1}$ of norm $\mathrm{nrd}(I_j)/\mathrm{nrd}(I_i)$ gives $x I_i = I_j$, forcing $[I_i] = [I_j]$ and $x \in O_i^\times$).
  2. For every negative fundamental discriminant $D < 0$ with principal reduced matrix $2 T_{\mathrm{prin}}(D) = \bigl(\begin{smallmatrix} 2 & b \\ b & (|D| + b^2)/2 \end{smallmatrix}\bigr)$,
     $$r_{L(I_i, I_j)}^{(2)}(2 T_{\mathrm{prin}}(D)) = \begin{cases} e_i \cdot \#\mathrm{Emb}(\mathcal{O}_D, O_i) & \text{if } i = j, \\ 0 & \text{if } i \ne j, \end{cases}$$
     where $\mathrm{Emb}(\mathcal{O}_D, O_i)$ is the set of ring embeddings $\mathcal{O}_D \hookrightarrow O_i$ (all automatically optimal when $D$ is fundamental).

*Needs:* QuaternionArithmetic §§1.1–1.5, 1.12, 3.1–3.3, 7.7; ThetaSeries §§2.1–2.5; Tau Ceti `QuaternionAlgebra.normForm`, `TauCeti.IntegralOrder.IsOrder`, `TauCeti.IntegralLattice.realModel`.

**Checks.**

- For the Hurwitz maximal order $O_H \subset B_{2,\infty}$ ($D = N = 2$, $h = 1$, $e_1 = 24$), $L(O_H, O_H) = O_H$ has Gram determinant $2^2 = 4$, level $2$, $r_{O_H}^{(1)}(2) = 24$, and is isometric to the $D_4$ root lattice.
- For any $i \ne j$ in $\mathrm{Cl}(R)$, $L(I_i, I_j)$ has minimum norm strictly exceeding $2$: on `gram32I12` and `gram37D` the diagonal entries are all $\ge 4$, giving $r^{(1)}(2) = 0$ and $r^{(2)}(2 T_{\mathrm{prin}}(D)) = 0$ for every $D < 0$.
- Omitting the scaling factor $\mathrm{nrd}(I)/\mathrm{nrd}(J)$ in the conjugation map $x \mapsto \frac{\mathrm{nrd}(I)}{\mathrm{nrd}(J)} \bar{x}$ fails to land in $L(J, I)$ whenever $\mathrm{nrd}(I) \ne \mathrm{nrd}(J)$.

### 0.2 Pizer orders of non-squarefree reduced discriminant

Let $B/\mathbb{Q}$ be a definite quaternion algebra of squarefree discriminant $D$, let $p \mid D$ be a ramified prime, $r \ge 1$ an integer, and $M \ge 1$ an integer coprime to $D$. Define a **Pizer order** $R \subset B$ of level $(p^{2r+1}, M)$ (Pizer 1976, §1; Pizer 1980, Definition 1.1) by its local completions $R_q = R \otimes_{\mathbb{Z}} \mathbb{Z}_q$:

- at $q = p$: $R_p$ is conjugate in $B_p^\times$ to $\mathcal{O}_{K_p} + \mathfrak{P}_p^{2r} = \mathcal{O}_{K_p} + p^r \mathcal{O}_p$, where $\mathcal{O}_p$ is the unique maximal order of the division algebra $B_p$, $\mathfrak{P}_p$ is its unique two-sided maximal ideal ($\mathfrak{P}_p^2 = p \mathcal{O}_p$), and $\mathcal{O}_{K_p}$ is the ring of integers of the unramified quadratic extension $K_p/\mathbb{Q}_p$ embedded in $B_p$;
- at every ramified prime $q \mid D$ with $q \ne p$: $R_q = \mathcal{O}_q$ is the unique maximal order of $B_q$;
- at every split prime $q \mid M$: $R_q$ is an Eichler order of level $q^{\mathrm{ord}_q(M)}$;
- at every prime $q \nmid D M$: $R_q$ is a maximal order of $B_q \cong M_2(\mathbb{Q}_q)$.

Prove the following core structural and counting API (Pizer 1976, Propositions 1.3–2.5, Theorem 2.3; Pizer 1980, §1–2):

- **Discriminant, index, normalizer, and genus.** Every Pizer order $R$ of level $(p^{2r+1}, M)$ has reduced discriminant $\mathrm{discrd}(R) = D p^{2r} M$ (equal to $p^{2r+1} M$ when $D = p$), local index $[\mathcal{O}_p : R_p] = p^{2r}$, local unit index $[\mathcal{O}_p^\times : R_p^\times] = p^{2r}$, local normalizer quotient $N_{B_p^\times}(R_p) / (\mathbb{Q}_p^\times R_p^\times) \cong \mathbb{Z}/2\mathbb{Z}$ (generated by a uniformizer $\pi_p \in \mathfrak{P}_p$ normalizing $K_p$), and all Pizer orders of level $(p^{2r+1}, M)$ form a single genus.
- **Pizer's mass formula.** The right ideal class set $\mathrm{Cl}(R)$ is finite and satisfies
  $$\mathrm{mass}(\mathrm{Cl}(R)) := \sum_{[I] \in \mathrm{Cl}(R)} \frac{1}{\# O_L(I)^\times} = \frac{1}{24} \, p^{2r} \prod_{q \mid D} (q - 1) \cdot M \prod_{q \mid M} \left(1 + \frac{1}{q}\right).$$
- **Local optimal embedding numbers and class number formula.** For a quadratic $\mathbb{Z}_p$-order $S_p$ of discriminant $d_p$ and conductor $p^f$, compute the local optimal embedding number $m(S_p, R_p; R_p^\times)$ (in particular, when $S_p = \mathcal{O}_{E_p}$ is maximal with $E_p/\mathbb{Q}_p$ unramified, $m(S_p, R_p; R_p^\times) = 2$ for every $r \ge 1$; when $E_p/\mathbb{Q}_p$ is split, $m = 0$; when $E_p/\mathbb{Q}_p$ is ramified, $m = 0$ for $r \ge 1$ — contrasting with $m = 1$ at the maximal order $r = 0$). Deduce the trace formula $\sum_{[I] \in \mathrm{Cl}(R)} m(S, O_L(I); O_L(I)^\times) = h(S) \prod_{q \mid N} m(S_q, R_q; R_q^\times)$ and Pizer's class-number formula for $\# \mathrm{Cl}(R)$.

*Needs:* §0.1; QuaternionArithmetic §§1.6–1.10, 3.2–3.5, 5.1–5.2, 6.1–6.6; Tau Ceti `TauCeti.QuaternionAlgebra.discNat`, `TauCeti.IntegralOrder.IsOrder`.

**Checks.**

- At $r = 0$, the local unit index $p^{2r} = 1$ and the mass formula specializes to Eichler's mass formula $\frac{1}{24} \prod_{q \mid D}(q - 1) \psi(M)$ (`QuaternionArithmetic` §5.2, with full unit counts $e_i = 2 w_i$).
- At $D = p = 2$, $r = 2$, $M = 1$ ($N = 32$): $\mathrm{mass} = \frac{1}{24} \cdot 2^4 = \frac{2}{3}$ (so $\sum 1/w_i = \frac{4}{3}$); for $S = \mathbb{Z}[i]$ ($\mathbb{Q}_2(i)/\mathbb{Q}_2$ ramified), $m(\mathbb{Z}_2[i], R_2; R_2^\times) = 0$, while for $S = \mathbb{Z}[\omega]$ ($\mathbb{Q}_2(\sqrt{-3})/\mathbb{Q}_2$ unramified), $m(\mathbb{Z}_2[\omega], R_2; R_2^\times) = 2$, giving class number $\# \mathrm{Cl}(R) = \frac{4}{3} + \frac{0}{4} + \frac{2}{3} = 2$.
- At $D = p = 2$, $r = 1$, $M = 1$ ($N = 8$): $\mathrm{mass} = \frac{1}{24} \cdot 4 = \frac{1}{6}$ ($\sum 1/w_i = \frac{1}{3}$), $\varepsilon_2 = 0$, $\varepsilon_3 = 2$, giving $\# \mathrm{Cl}(R) = \frac{1}{3} + \frac{2}{3} = 1$ (unique class with $e_1 = 6$, $w_1 = 3$).
- Dropping the unramified-extension condition on $K_p$ and setting $R_p = \mathbb{Z}_p + p^r \mathcal{O}_p$ gives a non-Pizer order of reduced discriminant $p^{3r+1}$ rather than $p^{2r+1}$, violating the level and class-number formulas.

### 0.3 Explicit level-32 Pizer orders in $B_{2,\infty}$ and level-37 maximal orders in $B_{37,\infty}$

Construct the two benchmark definite-quaternion class-set models used throughout Layers 1–5:

- **Level $N = 32$ in $B_{2,\infty} = \mathbb{H}[\mathbb{Q}, -1, -1]$.** Inside the Hurwitz maximal order $O_H$ (`QuaternionArithmetic` §1.13), exhibit the two non-conjugate Pizer orders $R_1, R_2$ of level $(2^5, 1)$ (each of index $16$ in a maximal order and reduced discriminant $32$) and a connecting ideal $I_{12}$ with $O_L(I_{12}) = R_2$ and $O_R(I_{12}) = R_1$, such that the Gram matrices of $2 \cdot q_{I, J}$ on $R_1$, $R_2$, and $I_{12}$ are
  $$G_{32, R_1} = \begin{pmatrix} 2 & -1 & 1 & 1 \\ -1 & 2 & -1 & -1 \\ 1 & -1 & 22 & -10 \\ 1 & -1 & -10 & 22 \end{pmatrix}, \quad
  G_{32, R_2} = \begin{pmatrix} 2 & -1 & -1 & 0 \\ -1 & 6 & 1 & 1 \\ -1 & 1 & 18 & 3 \\ 0 & 1 & 3 & 6 \end{pmatrix}, \quad
  G_{32, I_{12}} = \begin{pmatrix} 6 & 3 & 0 & -2 \\ 3 & 6 & -2 & 0 \\ 0 & -2 & 8 & -4 \\ -2 & 0 & -4 & 8 \end{pmatrix}.$$
  Prove that all three matrices are positive-definite even symmetric with $\det = 1024 = 32^2$ and exact level $32$, that $e_1 = \# R_1^\times = 6$, $e_2 = \# R_2^\times = 2$, $r_{I_{12}}^{(1)}(2) = 0$, and that $\frac{1}{6} + \frac{1}{2} = \frac{2}{3} = \mathrm{mass}(\mathrm{Cl}(R_1))$, certifying that $\{[R_1], [I_{12}]\}$ is the complete right ideal class set of $R_1$ (class number $h = 2$, type number $t = 2$).
- **Level $N = 37$ in $B_{37,\infty} = \mathbb{H}[\mathbb{Q}, -2, -37]$.** Verify $\mathrm{disc}(B_{37,\infty}) = 37$, and exhibit a maximal order $O_1$ and representatives $I_1 = O_1, I_2, I_3$ of the three right ideal classes $\mathrm{Cl}(O_1)$ ($h = 3$, type number $t = 2$ with $O_2 \cong O_3$ and $e_1 = e_2 = e_3 = 2$, mass $\frac{3}{2} = \frac{36}{24}$), such that the Gram matrices of $2 \cdot q$ on $O_2$ and the connecting ideal $I_{23} = I_3 I_2^{-1}$ are
  $$G_{37, C} = \begin{pmatrix} 2 & 1 & 0 & 1 \\ 1 & 8 & 1 & 4 \\ 0 & 1 & 10 & -2 \\ 1 & 4 & -2 & 12 \end{pmatrix}, \quad
  G_{37, D} = \begin{pmatrix} 4 & -1 & -1 & 0 \\ -1 & 4 & 2 & 1 \\ -1 & 2 & 6 & -2 \\ 0 & 1 & -2 & 20 \end{pmatrix},$$
  each positive-definite even symmetric with $\det = 1369 = 37^2$ and exact level $37$, with $r_C^{(1)}(2) = 2$, $r_D^{(1)}(2) = 0$, and Brandt matrix $T(2) = \bigl(\begin{smallmatrix} 1 & 1 & 1 \\ 1 & 0 & 2 \\ 1 & 2 & 0 \end{smallmatrix}\bigr)$.

*Needs:* §§0.1–0.2; QuaternionArithmetic §§1.13, 5.6, 6.7, 7.6; Tau Ceti `TauCeti.QuaternionAlgebra.hurwitzOrder`, `TauCeti.QuaternionAlgebra.normOne`.

**Checks.**

- $\det G_{32, R_1} = \det G_{32, R_2} = \det G_{32, I_{12}} = 1024 = 32^2$, and $\frac{1}{e_1} + \frac{1}{e_2} = \frac{1}{6} + \frac{1}{2} = \frac{2}{3}$.
- $\det G_{37, C} = \det G_{37, D} = 1369 = 37^2$, $r_{G_{37, C}}^{(1)}(2) = 2$, and $r_{G_{37, D}}^{(1)}(2) = 0$.
- At level $37$, the three eigenvectors of $T(2)$ are $v_E = (1, 1, 1)$ (eigenvalue $3$), $v_{37b} = (2, -1, -1)$ (eigenvalue $0$), and $v_{37a} = (0, 1, -1)$ (eigenvalue $-2$); the Atkin–Lehner involution $W_{37}$ swaps classes $2$ and $3$, acting by $+1$ on $v_E, v_{37b}$ and by $-1$ on $v_{37a}$.

### 0.4 Brandt pairings, Hecke operators, and Jacquet–Langlands realization for Eichler and Pizer orders

Extend the Brandt-module theory of `QuaternionArithmetic` §§7.1–7.5 to Pizer orders of reduced discriminant $N = D p^{2r} M$ and to all even weights $2k - 2$ ($k \ge 2$) via `QuaternionicModularForms` §§2.5, 3.1, 3.5:

- **Algebraic modular form spaces and pairings.** Define $M_{2k-4}(R)$ as the finite-dimensional $\mathbb{C}$-vector space of algebraic modular forms on $B^\times \backslash B_{\mathbb{A}_f}^\times / \widehat{R}^\times$ valued in $V_{2k-4} = \mathrm{Sym}^{2k-4}(\mathbb{C}^2)$ (at $k = 2$, $M_0(R) = \mathbb{C}^{\mathrm{Cl}(R)}$), with the positive-definite stabilizer-weighted Hermitian inner product $\langle f, g \rangle_R$ (`QuaternionicModularForms` §3.5), prime-to-$N$ Hecke/Brandt operators $A(n)$ ($\gcd(n, N) = 1$), and Atkin–Lehner involutions $W_q$ for every prime $q \mid N$ (using the unique non-trivial class of $N_{B_q^\times}(R_q) / (\mathbb{Q}_q^\times R_q^\times)$ at every $q \mid N$, including the Pizer prime $p$).
- **Self-adjointness and cuspidal decomposition.** Prove that the $A(n)$ ($\gcd(n, N) = 1$) and $W_q$ ($q \mid N$) pairwise commute and are self-adjoint with respect to $\langle \cdot, \cdot \rangle_R$, yielding an orthogonal decomposition $M_{2k-4}(R) = M_{2k-4}^{\mathrm{Eis}}(R) \oplus S_{2k-4}(R)$ (where $M_0^{\mathrm{Eis}}(R) = \mathbb{C} \cdot 1$ and $M_{2k-4}^{\mathrm{Eis}}(R) = 0$ for $k \ge 3$) and an orthogonal Hecke–Atkin–Lehner eigenbasis.
- **Global Jacquet–Langlands realization.** Applying `GL2AutomorphicRepresentationsAndTransfer` §§R17.3.1, R17.3.3, R17.3.9 and Pizer's local fixed-vector classification (Pizer 1980, Theorem 2.28; Hijikata–Pizer–Shemanske 1989): for every normalized newform $f \in S_{2k-2}^{\mathrm{new}}(\Gamma_0(N))$ whose local component $\pi_{f, q}$ is discrete series at every $q \mid D$ and admits a nonzero $R_p^\times$-fixed vector at the Pizer prime $p$ (in particular, at $N = 32$ and $k = 2$, the CM newform $f_{E_1}(z) = \eta(4z)^2 \eta(8z)^2 \in S_2(\Gamma_0(32))$), there exists a unique one-dimensional Hecke eigenspace $\mathbb{C} \cdot f_B \subset S_{2k-4}(R)$ sharing all good-prime Hecke eigenvalues $a_n(f)$ ($\gcd(n, N) = 1$) with $f$. The Atkin–Lehner eigenvalues correspond with a sign change at the ramified primes: $W_q f_B = -w_q(f) f_B$ for $q \mid D_B$ and $W_q f_B = w_q(f) f_B$ for $q \mid M$, where $w_q(f)$ is the classical Atkin–Lehner eigenvalue of $f$.

*Needs:* §§0.1–0.3; QuaternionArithmetic §§7.1–7.5; QuaternionicModularForms §§2.5, 3.1, 3.5; GL2AutomorphicRepresentationsAndTransfer §§R17.3.1, R17.3.3, R17.3.9; ModularForms Layer 3.

**Checks.**

- At $N = 32$ ($k = 2$, $e_1 = 6$, $e_2 = 2$), the constant function $1 = (1, 1)$ has $\langle 1, 1 \rangle_R = \frac{1}{6} + \frac{1}{2} = \frac{2}{3}$, and $f_{32} := (3, -1)$ satisfies $\langle f_{32}, 1 \rangle_R = \frac{3}{6} - \frac{1}{2} = 0$, $\langle f_{32}, f_{32} \rangle_R = \frac{9}{6} + \frac{1}{2} = 2$, and spans the one-dimensional cuspidal space $S_0(R_1)$ matching $f_{E_1} \in S_2(\Gamma_0(32))$ ($a_3 = 0$, $a_5 = -2$).
- At $N = 11$ ($k = 2$, $e_1 = 4$, $e_2 = 6$), $f_{11} := (2, -3)$ satisfies $\langle f_{11}, 1 \rangle_R = \frac{2}{4} - \frac{3}{6} = 0$ and matches $\eta(z)^2 \eta(11z)^2 \in S_2(\Gamma_0(11))$ ($a_2 = -2$, $a_3 = -1$, $a_5 = 1$).
- At $N = 37$ ($k = 2$, $e_1 = e_2 = e_3 = 2$), $S_0(O_1)$ is two-dimensional, spanned by the orthogonal eigenvectors $v_{37b} = (2, -1, -1)$ ($a_2 = 0$, $W_{37} = +1$) and $v_{37a} = (0, 1, -1)$ ($a_2 = -2$, $W_{37} = -1$); the classical eigenvalues are $w_{37}(37\mathrm{b}) = -1$ and $w_{37}(37\mathrm{a}) = +1$, the opposite signs, as $37$ is ramified in $B_{37,\infty}$.

### Examples

- Level $11$ (maximal order in $B_{11,\infty}$): $h = 2$, $(e_1, e_2) = (4, 6)$, mass $5/12$.
- Level $32$ (Pizer order of level $(2^5, 1)$ in $B_{2,\infty}$): $h = 2$, $(e_1, e_2) = (6, 2)$, mass $2/3$, explicit Gram matrices $G_{32, R_1}, G_{32, R_2}, G_{32, I_{12}}$ of determinant $1024$.
- Level $37$ (maximal order in $B_{37,\infty}$): $h = 3$, $t = 2$, $(e_1, e_2, e_3) = (2, 2, 2)$, mass $3/2$, explicit Gram matrices $G_{37, C}, G_{37, D}$ of determinant $1369$.

### Dependencies

QuaternionArithmetic §§1.1–1.10, 1.12–1.13, 3.1–3.5, 5.1–5.2, 5.6, 6.1–6.7, 7.1–7.7; QuaternionicModularForms §§2.5, 3.1, 3.5; GL2AutomorphicRepresentationsAndTransfer §§R17.3.1, R17.3.3, R17.3.9; ThetaSeries §§2.1–2.5; ModularForms Layer 3; Tau Ceti `QuaternionAlgebra.normForm`, `TauCeti.IntegralOrder.IsOrder`, `TauCeti.IntegralLattice.realModel`, `TauCeti.QuaternionAlgebra.discNat`, `TauCeti.QuaternionAlgebra.hurwitzOrder`, `TauCeti.QuaternionAlgebra.normOne`.

---

## Layer 1: Degree-two Siegel theta series of quaternion ideals and the Yoshida lift

This layer builds the Siegel theta series of connecting ideals across all degrees, constructs the scalar Yoshida lift $Y_k(f, g)$ for both weight $2$ and higher weights $k \ge 3$ via pluriharmonic polynomials, establishes Siegel $\Phi$-cuspidality, and proves the principal-matrix formula and Atkin–Lehner parity obstruction.

### 1.1 Degree-two Siegel theta series of connecting ideals

Let $R \subset B$ be an Eichler or Pizer order of reduced discriminant $N$ with right ideal class representatives $I_1, \dots, I_h$. Specializing `SiegelModularForms` §§5.1–5.2 to the positive-definite even rank-$4$ norm lattice $L(I_i, I_j)$ of §0.1, define for every degree $g \ge 0$ the Siegel theta series
$$\Theta_{I_j I_i^{-1}}^{(g)}(Z) := \Theta_{L(I_i, I_j)}^{(g)}(Z) = \sum_{v \in L(I_i, I_j)^g} \exp\bigl(\pi i \, \mathrm{tr}(\mathrm{Gram}(v) Z)\bigr) \qquad (Z \in \mathbb{H}_g).$$
Prove:

- **Modularity with trivial character.** For every $g \ge 1$, $\Theta_{I_j I_i^{-1}}^{(g)} \in M_2(\Gamma_0^{(g)}(N))$ with **trivial** nebentypus (using §0.1's determinant $N^2$, level $N$, and trivial discriminant character $\chi_L = 1$, fed into `SiegelModularForms` §5.2).
- **Symmetry and Fourier coefficients.** $\Theta_{I_j I_i^{-1}}^{(g)} = \Theta_{I_i I_j^{-1}}^{(g)}$ (from §0.1's conjugation isometry), and its Fourier coefficient at half-integral $T \ge 0$ is $a(\Theta_{I_j I_i^{-1}}^{(g)}; T) = r_{L(I_i, I_j)}^{(g)}(2T)$ (`SiegelModularForms` §§2.2, 5.1).
- **All-genera boundary pinch limit.** For every $g \ge 0$ and $Z \in \mathbb{H}_g$, $\lim_{t \to +\infty} \Theta_{I_j I_i^{-1}}^{(g+1)}(\mathrm{diag}(Z, i t)) = \Theta_{I_j I_i^{-1}}^{(g)}(Z)$ (`SiegelModularForms` §5.1); at $g = 0$ the constant value is $1$, and at $g = 1$ the series $\frac{1}{e_i} \Theta_{I_j I_i^{-1}}^{(1)}$ has $q$-expansion $\frac{1}{e_i} + \sum_{n \ge 1} T(n)_{ij} q^n$ matching `QuaternionArithmetic` §7.7.

*Needs:* §§0.1–0.2; SiegelModularForms §§1.3, 2.2, 3.1, 5.1–5.2; QuaternionArithmetic §7.7.

**Checks.**

- At $g = 0$, $\Theta_{I_j I_i^{-1}}^{(0)} = 1$ for every pair $(i, j)$, independent of the ideal class.
- At $g = 1$ and $N = 32$, $\frac{1}{6} \Theta_{R_1}^{(1)}$ has constant term $\frac{1}{6}$ and $q^1$-coefficient $\frac{6}{6} = 1$, whereas $\frac{1}{6} \Theta_{I_{12}}^{(1)}$ has constant term $\frac{1}{6}$ and $q^1$-coefficient $0$.
- Replacing the determinant $N^2$ by a non-square integer $N$ would introduce a nontrivial quadratic character $(\cdot / N)$ on $\Gamma_0^{(2)}(N)$; the quaternary norm lattice has square determinant $N^2$ and therefore trivial character.

### 1.2 Scalar weight-2 Yoshida lift $Y(f, g)$ and $\Phi$-cuspidality

For $f, g \in M_0(R)$ (weight-$2$ algebraic modular forms on $\mathrm{Cl}(R)$), define the **weight-$2$ Yoshida lift** (Yoshida 1980, §5–6):
$$Y(f, g)(Z) := \sum_{i=1}^h \sum_{j=1}^h \frac{f(I_i) g(I_j)}{e_i e_j} \, \Theta_{I_j I_i^{-1}}^{(2)}(Z) \qquad (Z \in \mathbb{H}_2).$$
Prove:

- **Modularity, bilinearity, and symmetry.** $Y(f, g) \in M_2(\Gamma_0^{(2)}(N))$, $Y$ is $\mathbb{C}$-bilinear and symmetric ($Y(f, g) = Y(g, f)$), and its Fourier coefficient at half-integral $T \ge 0$ is $a(Y(f, g); T) = \sum_{i,j=1}^h \frac{f(I_i) g(I_j)}{e_i e_j} r_{L(I_i, I_j)}^{(2)}(2T)$.
- **Explicit $\Phi$-image at $\infty$.** Writing $g^{\mathrm{conj}}$ for the complex conjugate function, $\Phi(Y(f, g))(\tau) = \langle f, 1 \rangle_R \langle g, 1 \rangle_R + \sum_{n \ge 1} \langle f, A(n) \bar{g} \rangle_R \, q^n$ (in particular, for real-valued $f, g$, the $n$-th coefficient is $\langle f, A(n) g \rangle_R$).
- **Cuspidality theorem** (Yoshida 1980, Theorem 6.1; Böcherer–Schulze-Pillot 1991, Proposition 2.1). If $f, g \in M_0(R)$ are simultaneous eigenforms of all good-prime Brandt operators $A(n)$ ($\gcd(n, N) = 1$) and Atkin–Lehner involutions $W_q$ ($q \mid N$) belonging to **distinct** Hecke eigenspaces (including the case where $f \in S_0(R)$ is a cuspidal eigenform and $g = 1$ is constant), then $\Phi(Y(f, g) \mid_2 \gamma) = 0$ for every $\gamma \in \mathrm{Sp}_4(\mathbb{Q})$, so $Y(f, g) \in S_2(\Gamma_0^{(2)}(N))$. Conversely, if $f \in S_0(R)$ is a nonzero real-valued cuspidal eigenform, then $\Phi(Y(f, f)) = \langle f, f \rangle_R \cdot f^{\mathrm{cl}} \ne 0$, so $Y(f, f) \in M_2(\Gamma_0^{(2)}(N)) \setminus S_2(\Gamma_0^{(2)}(N))$ is non-cuspidal.

*Needs:* §§0.4, 1.1; SiegelModularForms §§3.1–3.2, 5.1–5.2.

**Checks.**

- At $N = 32$ with $f_{32} = (3, -1)$ and $g = 1 = (1, 1)$ ($e_1 = 6$, $e_2 = 2$), expanding $2 Y(f_{32}, 1)$ yields $\frac{1}{6}(\Theta_{R_1}^{(2)} - 3 \Theta_{R_2}^{(2)} + 2 \Theta_{I_{12}}^{(2)})$, which vanishes identically in genus $0$ ($\frac{1 - 3 + 2}{6} = 0$) and genus $1$ ($\Phi(2 Y(f_{32}, 1)) = 0$), hence lies in $S_2(\Gamma_0^{(2)}(32))$.
- At $N = 37$ with $f = g = v_{37a} = (0, 1, -1)$ ($e_2 = e_3 = 2$, $O_2 \cong O_3$), $Y(v_{37a}, v_{37a}) = \frac{1}{2}(\Theta_{O_2}^{(2)} - \Theta_{I_{23}}^{(2)})$ has $\Phi(Y(v_{37a}, v_{37a})) = f_{37a1} \ne 0$ (non-cuspidal), demonstrating that the distinct-eigenspace hypothesis cannot be dropped.
- Omitting the cusp conditions at $\gamma \in \mathrm{Sp}_4(\mathbb{Q}) \setminus \Gamma_0^{(2)}(N)$ would fail to verify cuspidality at non-$\infty$ boundary components of $\Gamma_0^{(2)}(N) \backslash \mathbb{H}_2$; the proof checks $\Phi(Y(f, g) \mid_2 \gamma) = 0$ across all cusps via local Weil-representation / theta-transformation formulas.

### 1.3 Higher-weight scalar Yoshida lifts via pluriharmonic polynomials

Let $k \ge 2$ be an integer and set $\nu := k - 2 \ge 0$, so $2k - 2$ is even and $k = ((2k - 2) + 2)/2$. On $B_\mathbb{R} := B \otimes_{\mathbb{Q}} \mathbb{R} \cong \mathbb{H}$, identify $\mathrm{SO}(B_\mathbb{R}) \cong (\mathbb{H}^1 \times \mathbb{H}^1) / \{\pm 1\}$ and decompose $\Lambda^2 B_\mathbb{R} \cong \mathbb{R}^3_+ \oplus \mathbb{R}^3_-$ into self-dual and anti-self-dual pure-quaternion bivectors, where $(q_1, q_2) \in \mathbb{H}^1 \times \mathbb{H}^1$ acts on $\mathbb{R}^3_+$ by conjugation by $q_1$ (and trivially on $q_2$). Prove:

- **Pluriharmonic representation realization.** Sending a homogeneous harmonic polynomial $Q$ of degree $\nu$ on $\mathbb{R}^3_+$ (forming the irreducible $\mathrm{SU}(2)$-representation $\mathrm{Sym}^{2\nu}(\mathbb{C}^2) \cong V_{2k-4}$) to the polynomial $P_Q(x_1, x_2) := Q(\pi_+(x_1 \wedge x_2))$ on $B_\mathbb{R}^2$ defines an $\mathrm{SO}(B_\mathbb{R})$-equivariant linear isomorphism onto the space of pluriharmonic polynomials of scalar $\mathrm{GL}_2$-weight $\det^\nu$ ($P(X A) = \det(A)^\nu P(X)$, total degree $2\nu$, `SiegelModularForms` §5.3) on which the second $\mathbb{H}^1$-factor acts trivially (Yoshida 1984, §2; Böcherer–Schulze-Pillot 1991, §1).
- **Higher-weight Yoshida lift.** For $f \in M_{2k-4}(R)$ and $g \in M_0(R)$, define
  $$Y_k(f, g)(Z) := \sum_{i=1}^h \sum_{j=1}^h \frac{g(I_j)}{e_i e_j} \, \Theta_{L(I_i, I_j),\, P_{f(I_i)}}^{(2)}(Z) \qquad (Z \in \mathbb{H}_2),$$
  using `SiegelModularForms` §5.3's pluriharmonic theta series $\Theta_{L, P}^{(2)}$ (with $P_{f(I_i)}$ normalized by $\mathrm{nrd}(I_j I_i^{-1})^{-\nu}$ to preserve invariance under $O_i^\times$ and independence of representatives).
- **Modularity and automatic cuspidality for $k \ge 3$.** Prove that $Y_k(f, g) \in M_k(\Gamma_0^{(2)}(N))$, that $Y_2(f, g) = Y(f, g)$ of §1.2, and that for every $k \ge 3$ ($\nu \ge 1$), $Y_k(f, g) \in S_k(\Gamma_0^{(2)}(N))$ is automatically a cusp form (by `SiegelModularForms` §5.3, since every nonzero polynomial of weight $\det^\nu$ with $\nu \ge 1$ vanishes on matrices with a zero column).

*Needs:* §§0.4, 1.1–1.2; SiegelModularForms §§1.1, 3.2, 5.3; QuaternionicModularForms §2.5.

**Checks.**

- At $k = 2$ ($\nu = 0$), $\mathrm{Sym}^0(\mathbb{C}^2) = \mathbb{C}$, $P_c(x_1, x_2) = c$ is constant, and $Y_2(f, g)$ recovers §1.2 verbatim.
- At $k = 3$ ($\nu = 1$), $P_Q(x_1, x_2)$ is linear in the $2 \times 2$ minors of $(x_1, x_2)$ (total degree $2$), transforms by $\det(A)^1$, and vanishes whenever $x_1 = 0$ or $x_2 = 0$; hence $Y_3(f, g) \in S_3(\Gamma_0^{(2)}(N))$ even when $g = 1$ (unlike $k = 2$, where $Y_2(1, 1)$ is non-cuspidal).
- Note that `SiegelModularForms` §1.3 forces $M_k(\Gamma_2) = 0$ for odd $k$ only when $g k$ is odd; in degree $g = 2$, $2k$ is always even, so odd scalar weights $k \ge 3$ on $\Gamma_0^{(2)}(N)$ are non-trivial and arise from weight-$(2k-2)$ forms $f$ with $2k - 2 \equiv 0 \pmod 4$.

### 1.4 Nonvanishing criterion and Atkin–Lehner parity of Yoshida lifts

Prove the algebraic obstructions and detection criteria for $Y_k(f, g)$:

- **Principal-matrix embedding formula ($k = 2$).** For every $f, g \in M_0(R)$ and every negative fundamental discriminant $D < 0$, §0.1's norm-one diagonal lemma gives
  $$a\bigl(Y(f, g); T_{\mathrm{prin}}(D)\bigr) = \sum_{i=1}^h \frac{f(I_i) g(I_i)}{e_i} \, \#\mathrm{Emb}(\mathcal{O}_D, O_i).$$
  In particular, for $g = 1$, $a(Y(f, 1); T_{\mathrm{prin}}(D)) = \sum_{i=1}^h \frac{f(I_i)}{e_i} \#\mathrm{Emb}(\mathcal{O}_D, O_i)$.
- **Atkin–Lehner parity obstruction** (Yoshida 1980, Proposition 6.2; Böcherer–Schulze-Pillot 1991, Proposition 2.2). For any prime $q \mid D$ (ramified in $B$, including the Pizer prime $p$), if $f \in M_{2k-4}(R)$ and $g \in M_0(R)$ are eigenforms of the Atkin–Lehner involution $W_q$ with opposite signs ($\varepsilon_q(f) \varepsilon_q(g) = -1$), then $Y_k(f, g) = 0$ identically on $\mathbb{H}_2$.
- **Explicit nonvanishing and vanishing witnesses.**
  1. At $N = 11$: $W_{11}$ acts trivially on $\mathrm{Cl}(O)$, and $Y(f_{11}, 1) \in S_2(\Gamma_0^{(2)}(11))$ is nonzero (evaluated at $T_{\mathrm{prin}}(-3)$ or $T_{\mathrm{prin}}(-4)$).
  2. At $N = 32$: $y_0 := 2 Y(f_{32}, 1) \in S_2(\Gamma_0^{(2)}(32))$ satisfies $a(y_0; T_{\mathrm{prin}}(-3)) = 2 \ne 0$, hence $y_0 \ne 0$ on $\mathbb{H}_2$ despite vanishing identically in genera $0$ and $1$.
  3. At $N = 37$: since $W_{37}(v_{37a}) = -v_{37a}$ while $W_{37}(1) = 1$ and $W_{37}(v_{37b}) = v_{37b}$, the parity obstruction forces $Y(v_{37a}, 1) = 0$ and $Y(v_{37a}, v_{37b}) = 0$ identically, whereas $Y(v_{37b}, 1) \in S_2(\Gamma_0^{(2)}(37))$ and $Y(v_{37a}, v_{37a}) \in M_2(\Gamma_0^{(2)}(37))$ are both nonzero.

*Needs:* §§0.3, 1.2–1.3; QuaternionArithmetic §§3.7, 6.1.

**Checks.**

- At $N = 32$ and $D = -3$: $R_1$ contains $\mathbb{Z}[\omega]$ with $\#\mathrm{Emb}(\mathbb{Z}[\omega], R_1) = 2$ and $e_1 = 6$, while $R_2$ has $\#\mathrm{Emb}(\mathbb{Z}[\omega], R_2) = 0$; hence $2 a(Y(f_{32}, 1); T_{\mathrm{prin}}(-3)) = 2 \cdot \frac{3}{6} \cdot 2 = 2 \ne 0$.
- At $N = 37$: $Y(v_{37a}, v_{37b}) = 0$ even though $v_{37a} \ne 0$, $v_{37b} \ne 0$, and $v_{37a} \perp v_{37b}$, confirming that orthogonality alone does not guarantee nonvanishing when Atkin–Lehner signs disagree.

### Examples

- $2 Y(f_{32}, 1) = \frac{1}{6}(\Theta_{R_1}^{(2)} - 3 \Theta_{R_2}^{(2)} + 2 \Theta_{I_{12}}^{(2)}) \in S_2(\Gamma_0^{(2)}(32))$: vanishes in genera $0$ and $1$, has $a(T_{\mathrm{prin}}(-3)) = 2$.
- $Y(v_{37a}, v_{37a}) = \frac{1}{2}(\Theta_{O_2}^{(2)} - \Theta_{I_{23}}^{(2)}) \in M_2(\Gamma_0^{(2)}(37))$: non-cuspidal with $\Phi$-image $f_{37a1}$; $Y(v_{37a}, 1) = Y(v_{37a}, v_{37b}) = 0$.

### Dependencies

Layer 0; SiegelModularForms §§1.1, 1.3, 2.2, 3.1–3.2, 5.1–5.3; QuaternionArithmetic §§3.7, 6.1, 7.7; QuaternionicModularForms §2.5.

---

## Layer 2: Hecke equivariance and spinor $L$-function factorization

This layer proves that Yoshida lifts are simultaneous Hecke eigenforms away from the level $N$ and computes their exact Satake parameters and quartic spinor $L$-functions.

### 2.1 Good-prime Hecke equivariance on $\Gamma_0^{(2)}(N)$

Using the congruence-level degree-$2$ Hecke operators $T(p)$ and $T_1(p^2)$ for primes $p \nmid N$ (`SiegelModularForms` §7.3) and the degree-$2$ Fourier-coefficient formula (`SiegelModularForms` §7.5), prove **Yoshida's Hecke equivariance theorem** (Yoshida 1980, Proposition 5.2 and Theorem 6.1; Yoshida 1984, Theorem 3.7; Böcherer–Schulze-Pillot 1991, §2):

- **Commutation relation on quaternary theta series.** For any prime $p \nmid N$ and any connecting ideal $I_j I_i^{-1}$, express the action of $T(p)$ and $T_1(p^2)$ on the pluriharmonic Siegel theta series $\Theta_{L(I_i, I_j), P}^{(2)}$ in terms of the Brandt operators $A(p)$ acting on the left and right ideal classes $I_i$ and $I_j$ (via the Eichler–Freitag commutation relation on $p$-neighbor sublattices of rank-$4$ lattices).
- **Eigenvalue identities.** If $f \in M_{2k-4}(R)$ is an eigenform of $A(p)$ with eigenvalue $a_p(f)$ and $g \in M_0(R)$ is an eigenform of $A(p)$ with eigenvalue $a_p(g)$, then $F = Y_k(f, g) \in M_k(\Gamma_0^{(2)}(N))$ is a simultaneous eigenform of $T(p)$ and $T_1(p^2)$ (and hence of $T(p^2)$) with eigenvalues
  $$\lambda_F(T(p)) = a_p(f) + p^{k-2} a_p(g),$$
  $$\lambda_F(T_1(p^2)) = p^{k-3} a_p(f) a_p(g) + (p^2 - 1) p^{2k-6},$$
  $$\lambda_F(T(p^2)) = a_p(f)^2 + p^{k-2} a_p(f) a_p(g) + p^{2k-4} a_p(g)^2 - p^{2k-4} - 2 p^{2k-3}.$$

*Needs:* §§0.4, 1.2–1.3; SiegelModularForms §§7.3–7.5.

**Checks.**

- At $k = 2$: $\lambda_F(T(p)) = a_p(f) + a_p(g)$ and $\lambda_F(T(p^2)) = a_p(f)^2 + a_p(f) a_p(g) + a_p(g)^2 - 1 - 2p$, so $\lambda(p)^2 - \lambda(p^2) - 1 = a_p(f) a_p(g) + 2p$.
- Eisenstein consistency check at $k = 4$, $p = 2$: substituting the Eisenstein eigenvalues $a_2(E_6) = 1 + 2^5 = 33$ and $a_2(E_2) = 1 + 2 = 3$ yields $\lambda(T(2)) = 33 + 4 \cdot 3 = 45$ and $\lambda(T_1(4)) = 2 \cdot 33 \cdot 3 + 3 \cdot 4 = 210$, matching `SiegelModularForms` §7.4 for $\psi_4 = E_4^{(2)}$ (a linear error such as $(p - 1) p^{2k-5}$ in $\lambda(T_1(p^2))$ would give $206 \ne 210$).
- At $N = 32$ for $F = 2 Y(f_{32}, 1)$ ($a_p(f_{E_1})$ and $a_p(1) = 1 + p$): at $p = 3$ ($a_3(f_{E_1}) = 0$), $\lambda_F(T(3)) = 0 + 4 = 4$; at $p = 5$ ($a_5(f_{E_1}) = -2$), $\lambda_F(T(5)) = -2 + 6 = 4$.

### 2.2 Satake parameters and spinor $L$-function factorization

From §2.1 and `SiegelModularForms` §§7.4, 8.1–8.2, prove:

- **Satake parameters at good primes.** For every prime $p \nmid N$, write the degree-one Euler factors as $1 - a_p(f) X + p^{2k-3} X^2 = (1 - \beta_1 X)(1 - \beta_2 X)$ and $1 - a_p(g) X + p X^2 = (1 - \gamma_1 X)(1 - \gamma_2 X)$. If $F = Y_k(f, g) \ne 0$, its Satake parameters $(\alpha_0, \alpha_1, \alpha_2)$ in `SiegelModularForms` §7.4's arithmetic normalization ($\alpha_0^2 \alpha_1 \alpha_2 = p^{2k-3}$) are represented by
  $$(\alpha_0, \alpha_1, \alpha_2) = \bigl(\beta_1,\; p^{k-2} \gamma_1 / \beta_1,\; p^{k-2} \gamma_2 / \beta_1\bigr),$$
  so the four spinor roots $\{\alpha_0, \alpha_0 \alpha_1, \alpha_0 \alpha_2, \alpha_0 \alpha_1 \alpha_2\}$ are $\{\beta_1, \beta_2, p^{k-2} \gamma_1, p^{k-2} \gamma_2\}$, and the quartic spinor Euler factor factors as
  $$Q_p(F, X) = \bigl(1 - a_p(f) X + p^{2k-3} X^2\bigr) \bigl(1 - p^{k-2} a_p(g) X + p^{2k-3} X^2\bigr).$$
- **Spinor $L$-function factorization and functional equation.** On the half-plane of absolute convergence $\mathrm{Re}\, s > k + 1$ (`SiegelModularForms` §8.2), the partial spinor $L$-function factors as
  $$L^N(s, Y_k(f, g), \mathrm{spin}) = L^N(s, f) \, L^N(s - k + 2, g).$$
  In particular, for $k = 2$, $L^N(s, Y(f, g), \mathrm{spin}) = L^N(s, f) \, L^N(s, g)$; and when $g = 1$ ($a_p(1) = 1 + p$), $L^N(s, Y_k(f, 1), \mathrm{spin}) = \zeta^N(s - k + 2) \, \zeta^N(s - k + 1) \, L^N(s, f)$. Using the degree-one analytic continuations and functional equations of `ModularForms` Layer 7 (`LFunctions` Layer 0), deduce meromorphic continuation to $\mathbb{C}$ (entire when $f, g$ are both cuspidal) and the functional equation relating $s$ to $2k - 2 - s$ (center $s = k - 1$).
- **Ramanujan–Petersson dichotomy.** When both $f$ and $g$ are cuspidal newforms, all four spinor roots at every $p \nmid N$ satisfy $|\alpha| = p^{(2k-3)/2}$ (Ramanujan–Petersson, that is Deligne's bound $|a_p(f)| \le 2 p^{(2k-3)/2}$ for the newform $f$ and the Eichler–Shimura bound $|a_p(g)| \le 2\sqrt{p}$ for $g$; `ModularForms` does not own Deligne's bound, so for $k \ge 3$ this item is conditional on it and is stated as such, while for $k = 2$ both bounds are the weight-two Hasse–Weil bound); when $g = 1$, the spinor roots include $p^{k-1}$ and $p^{k-2}$, violating Ramanujan–Petersson just as for Saito–Kurokawa lifts.

*Needs:* §2.1; SiegelModularForms §§7.4, 8.1–8.2; ModularForms Layer 7; LFunctions Layer 0.

**Checks.**

- Product constraint: $\alpha_0^2 \alpha_1 \alpha_2 = \beta_1^2 \cdot \frac{p^{2k-4} \gamma_1 \gamma_2}{\beta_1^2} = p^{2k-4} \cdot p = p^{2k-3}$, matching `SiegelModularForms` §7.4.
- Shift sign check at $k = 4$: $L(s, f)$ ($f$ of weight $6$) has functional-equation center $s = 3$, and $L(s - 2, g)$ ($g$ of weight $2$, center $1$) has center $s - 2 = 1 \iff s = 3$, matching the spinor center $k - 1 = 3$; the opposite shift $L(s + k - 2, g) = L(s + 2, g)$ would have center $s = -1$ and $X^4$-coefficient $p^2 \ne p^{10}$ and is wrong.
- At $g = 1$ and $k = 10$ ($f$ of weight $18$), $Q_p = (1 - p^8 X)(1 - p^9 X) Q_p(f, X)$, matching the Saito–Kurokawa Euler factor of $\chi_{10}$ in `SiegelModularForms` §8.2.

### Examples

- $Y(f_{11}, 1) \in S_2(\Gamma_0^{(2)}(11))$: $L^{11}(s, Y(f_{11}, 1), \mathrm{spin}) = \zeta^{11}(s) \, \zeta^{11}(s - 1) \, L^{11}(s, f_{11})$, with $\lambda(T(2)) = -2 + 3 = 1$, $\lambda(T(3)) = -1 + 4 = 3$, $\lambda(T(5)) = 1 + 6 = 7$.
- $2 Y(f_{32}, 1) \in S_2(\Gamma_0^{(2)}(32))$: $L^{32}(s, 2 Y(f_{32}, 1), \mathrm{spin}) = \zeta^{32}(s) \, \zeta^{32}(s - 1) \, L^{32}(s, E_1)$.

### Dependencies

Layers 0–1; SiegelModularForms §§7.3–7.5, 8.1–8.2; ModularForms Layer 7; LFunctions Layer 0.

---

## Layer 3: Gross's definite-quaternion central-value formula and Waldspurger comparison

This layer builds Gross's height pairing and class-refined embedding vectors on definite quaternion orders, extends Gross's (1987) Rankin–Selberg central-value formula from prime levels to composite Eichler and Pizer levels, and proves exact compatibility with both the adelic Waldspurger period formula (`GrossZagierAndArithmeticHeights`) and the half-integral weight Waldspurger theorem (`HalfIntegralWeightModularForms`).

### 3.1 Gross's height pairing and embedding vectors $e_{D, A}$ on definite quaternion orders

Let $R \subset B$ be an Eichler or Pizer order of reduced discriminant $N$ with right ideal class representatives $I_1, \dots, I_h$ and left orders $O_i = O_L(I_i)$, and let $D < 0$ be a fundamental discriminant with imaginary quadratic field $K = \mathbb{Q}(\sqrt{D})$, maximal order $\mathcal{O}_D$, unit half-count $u_D = \#\mathcal{O}_D^\times / 2 \in \{1, 2, 3\}$, and ideal class group $\mathrm{Cl}(D) = \mathrm{Pic}(\mathcal{O}_D)$ (`IntegralLattices` Layer B; `TauCeti.BinaryQuadraticForm.picClass`). Prove and construct:

- **Class-group action on optimal embeddings.** Given an embedding $\varphi : \mathcal{O}_D \hookrightarrow O_i$ and an invertible ideal $\mathfrak{a} \subset \mathcal{O}_D$, the right $O_i$-ideal $\varphi(\mathfrak{a}) O_i$ transports $[I_i]$ to a well-defined class $[\varphi(\mathfrak{a}) I_i] \in \mathrm{Cl}(R)$ depending only on the class $[\mathfrak{a}] \in \mathrm{Cl}(D)$ and the $O_i^\times$-conjugacy class of $\varphi$; this defines a free action of $\mathrm{Cl}(D)$ on the disjoint union $\bigsqcup_{i=1}^h \mathrm{Emb}(\mathcal{O}_D, O_i) / O_i^\times$ (Gross 1987, §3; Voight, Ch. 30).
- **Gross embedding vectors and oriented twisted toric periods.** Fix a local orientation set $\Sigma_N(D) := \prod_{q \mid N} (\mathrm{Emb}(\mathcal{O}_{D,q}, R_q) / R_q^\times)$ (of cardinality $2^{\omega(N)}$ whenever $\gcd(D, N) = 1$, $\chi_D(q) = -1$ at all $q \mid D_B$ including any Pizer prime $p$, and $\chi_D(q) = +1$ at all $q \mid M$, with the Atkin–Lehner involutions $W_q$ acting simply transitively on $\Sigma_N(D)$). For each local orientation $\sigma \in \Sigma_N(D)$ and ideal class $A \in \mathrm{Cl}(D)$, define the **class-refined oriented embedding vector** $e_{D, A}^{(\sigma)} \in \mathbb{Z}[\mathrm{Cl}(R)]$ (whose sum over $A$ and $\sigma$ has $i$-th coordinate $m(\mathcal{O}_D, O_i; O_i^\times)$). For any character $\Lambda : \mathrm{Cl}(D) \to \mathbb{C}^\times$ and $f \in M_0(R)$, define the **oriented $\Lambda$-twisted Gross toric period**
  $$P_{D, \Lambda}^{(\sigma)}(f) := \sum_{i=1}^h f(I_i) \sum_{\substack{[\varphi] \in \mathrm{Emb}(\mathcal{O}_D, O_i) / O_i^\times \\ \mathrm{loc}(\varphi) = \sigma}} \Lambda([\varphi]),$$
  and write $P_{D, \Lambda}(f) := \sum_{\sigma \in \Sigma_N(D)} P_{D, \Lambda}^{(\sigma)}(f)$ for the unoriented sum, normalized so that for $\Lambda = 1$,
  $$P_{D, 1}(f) = \sum_{i=1}^h f(I_i) \, m(\mathcal{O}_D, O_i; O_i^\times) = 2 u_D \sum_{i=1}^h \frac{f(I_i)}{e_i} \#\mathrm{Emb}(\mathcal{O}_D, O_i) = 2 u_D \, a\bigl(Y(f, 1); T_{\mathrm{prin}}(D)\bigr).$$
- **Higher-weight toric periods ($k \ge 2$).** For $f \in M_{2k-4}(R)$ valued in $V_{2k-4} = \mathrm{Sym}^{2k-4}(\mathbb{C}^2)$ and each embedding $\varphi : \mathcal{O}_D \hookrightarrow O_i$, construct the canonical $\varphi(K^\times)$-invariant functional $v_\varphi \in V_{2k-4}^\vee$ (unique up to sign, determined by the quadratic polynomial of $\varphi(\sqrt{D})$ on $\mathbb{C}^2$; Böcherer–Schulze-Pillot 1991, §1; Gross 1987, §12) and define $P_{D, \Lambda}^{(\sigma)}(f) := \sum_{i=1}^h \sum_{[\varphi],\, \mathrm{loc}(\varphi) = \sigma} \Lambda([\varphi]) \langle v_\varphi, f(I_i) \rangle$.
- **Gross height pairing.** On the divisor module $\mathbb{Z}[\mathrm{Cl}(R)]$ with pairing $\langle [I_i], [I_j] \rangle_{\mathrm{div}} = w_i \delta_{ij}$ (`QuaternionArithmetic` §7.3), prove the $m$-th Brandt height identity $\langle e_{D, A}, T(m) e_{D, B} \rangle_{\mathrm{div}}$ counts quaternions $\alpha \in I_j I_i^{-1}$ of norm $m$ intertwining embeddings in classes $A$ and $B$.

*Needs:* §§0.2, 0.4, 1.4; QuaternionArithmetic §§6.1–6.4, 7.3; IntegralLattices Layer B; Tau Ceti `TauCeti.BinaryQuadraticForm.picClass`.

**Checks.**

- At $N = 32$, $D = -3$ ($u_{-3} = 3$, $e_1 = 6$, $e_2 = 2$, $f_{32} = (3, -1)$): $m(\mathbb{Z}[\omega], R_1; R_1^\times) = 2$, $m(\mathbb{Z}[\omega], R_2; R_2^\times) = 0$, so $P_{-3, 1}(f_{32}) = 3 \cdot 2 = 6$, and $\frac{1}{2 u_{-3}} P_{-3, 1}(f_{32}) = \frac{6}{6} = 1 = a(Y(f_{32}, 1); T_{\mathrm{prin}}(-3))$, matching $2 Y(f_{32}, 1)$ having coefficient $2$.
- At $N = 37$, $D = -8$ ($37$ inert in $\mathbb{Q}(\sqrt{-2})$, $u_{-8} = 1$, $h(-8) = 1$): the sum of optimal embedding numbers across the three classes is $1 - (-8/37) = 2$, forced by $W_{37}$-symmetry to lie on class $1$ ($m_1 = 2$, $m_2 = m_3 = 0$), so $P_{-8, 1}(v_{37a}) = 0$ while $P_{-8, 1}(v_{37b}) = 2 \cdot 2 = 4 \ne 0$.
- Replacing $2 u_D$ by $u_D$ in the identity $P_{D, 1}(f) = 2 u_D \, a(Y(f, 1); T_{\mathrm{prin}}(D))$ fails already at $D = -3$, $N = 32$ by a factor of $2$.

### 3.2 Rankin–Selberg unfolding at $s = 1$ and local CRT trace factorization

Prove the explicit holomorphic kernel identities underlying Gross's central-value formula across both prime levels and composite/Pizer levels:

- **Prime-level Gross kernel identity** (Gross 1987, §§6–10; consuming `GrossZagierAndArithmeticHeights` §§6.69, 6.72–6.73). For prime level $N = p$ and fundamental $D < 0$ with $\chi_D(p) = -1$, prove that for every $A \in \mathrm{Cl}(D)$ the weight-$2$ holomorphic Rankin–Selberg kernel $g_{D, A}(z) = \sum_{m \ge 0} b(m, A) q^m \in M_2(\Gamma_0(p))$ of `GrossZagierAndArithmeticHeights` §6.69 coincides identically with the Gross height-pairing generating series built from $\langle e_{D, A}, T(m) e_{D, 1} \rangle_{\mathrm{div}}$ (by term-by-term comparison of representation numbers via the genus-sum filter of `GrossZagierAndArithmeticHeights` §6.73 and quaternion norm-trace counting), and satisfies
  $$L(f, A, 1) = \frac{8 \pi^2}{\sqrt{|D|}} \, \langle f, g_{D, A} \rangle_{\Gamma_0(p)}$$
  for every newform $f \in S_2(\Gamma_0(p))$.
- **Composite Eichler and Pizer CRT trace factorization.** Extend the trace identity $\mathrm{Tr}_{\Gamma_0(N|D|)}^{\Gamma_0(N)}(\theta_A(z) E_1(N z))$ to composite squarefree Eichler levels $N = D_B M$ ($\chi_D(q) = -1$ for $q \mid D_B$, $\chi_D(q) = +1$ for $q \mid M$) and to Pizer levels $N = p^{2r+1} M$ ($\chi_D(p) = -1$, $\chi_D(q) = +1$ for $q \mid M$, with $\gcd(D, N) = 1$; in particular, $N = 32 = 2^5$ for all $D = -n$ with squarefree $n \equiv 3 \pmod 8$, where $\chi_{-n}(2) = -1$). By Chinese Remainder Theorem factorization of the coset representatives $\Gamma_0(N|D|) \backslash \Gamma_0(N)$ into local factors at primes dividing $N$ and primes dividing $D$, prove that the Fourier coefficients of the traced Rankin–Selberg kernel match the Gross height-pairing series on $\mathrm{Cl}(R)$ up to an explicit local product determined by the local embedding counts $m(\mathcal{O}_{D, q}, R_q; R_q^\times)$ of §0.2.

*Needs:* §§0.2, 0.4, 3.1; GrossZagierAndArithmeticHeights §§6.69, 6.72–6.73; ModularForms Layers 6–7; ThetaSeries Layer 7.

**Checks.**

- At $N = 11$, $D = -7$ ($\chi_{-7}(11) = -1$, $h(-7) = 1$, $u_{-7} = 1$), the constant term of $g_{-7, 1}$ is $\frac{1}{2}$ (matching `GrossZagierAndArithmeticHeights` §6.69) and the $q^1$-coefficient matches the embedding height sum $\langle e_{-7}, e_{-7} \rangle_{\mathrm{div}}$.
- At $N = 32$, $D = -n$ with squarefree $n \equiv 3 \pmod 8$: $\gcd(-n, 32) = 1$ and $\chi_{-n}(2) = (-n/2) = -1$ (inert at $2$), so the local CRT trace factor at $p = 2$ is independent of $n \equiv 3 \pmod 8$ and matches $m(\mathcal{O}_{-n, 2}, R_2; R_2^\times) = 2$ for every such $n$.
- For $n \equiv 7 \pmod 8$, $\chi_{-n}(2) = +1$ (split at $2$): $\mathbb{Q}_2(\sqrt{-n}) \cong \mathbb{Q}_2 \times \mathbb{Q}_2$ does not embed in $B_{2,\infty} \otimes \mathbb{Q}_2$, so $e_{-n} = 0$. The central-value formula of §3.3 does not apply to these discriminants, because its local hypothesis at $2$ fails; the vanishing $L(E_n, 1) = 0$ for $n \equiv 7 \pmod 8$ comes from the root number (§5.2), not from this formula.

### 3.3 Gross's definite-quaternion central-value formula (prime and Pizer levels)

Prove **Gross's central-value formula** (Gross 1987, Proposition 11.2, Corollary 11.6, Theorem 13.5) and its composite/Pizer extension:

- **Main central-value identity.** Let $R \subset B$ be an Eichler order of squarefree reduced discriminant $N = D_B M$ or a Pizer order of reduced discriminant $N = p^{2r+1} M$, let $f \in S_2^{\mathrm{new}}(\Gamma_0(N))$ be a normalized newform with Jacquet–Langlands transfer $f_B \in S_0(R)$ (§0.4), and let $D < 0$ be a fundamental discriminant coprime to $N$ satisfying $\chi_D(q) = -1$ for all $q \mid D_B$ and $\chi_D(q) = +1$ for all $q \mid M$. Then for any chosen local orientation $\sigma \in \Sigma_N(D)$ and every character $\Lambda : \mathrm{Cl}(D) \to \mathbb{C}^\times$,
  $$L(f_K \otimes \Lambda, 1) = \frac{4 \pi^2 \, \langle f, f \rangle_{\Gamma_0(N)}}{u_D^2 \sqrt{|D|}} \cdot c_{\mathrm{loc}}(f, R, D, \Lambda) \cdot \frac{\bigl|P_{D, \Lambda}^{(\sigma)}(f_B)\bigr|^2}{\langle f_B, f_B \rangle_R},$$
  where the positive local factor $c_{\mathrm{loc}}(f, R, D, \Lambda)$ is specified as follows. (i) At prime level $N = p$ (so $\chi_D(p) = -1$), $c_{\mathrm{loc}} = 1$; since $\langle f_B, f_B \rangle_w = 2 \langle f_B, f_B \rangle_R$, the scalar $4\pi^2 / \langle f_B, f_B \rangle_R$ is Gross 1987 Proposition 11.2's $8\pi^2 / \langle f_B, f_B \rangle_w$. (ii) At general level the statement to prove is an existence statement: there is a positive real number $c_{\mathrm{loc}}$, depending only on $(f, R)$ and on the isomorphism classes of the local data $(K_q, \Lambda_q, \sigma_q)$ at the primes $q \mid N$, for which the identity holds for every such $D$ and $\Lambda$. Its value is not fixed in this section; §3.4 identifies it with a product of normalized local toric integrals at the primes $q \mid N$. (iii) In particular, at Pizer level $N = 32$ with $\Lambda = 1$, $c_{\mathrm{loc}}$ takes a single value on all $D = -n$ with squarefree $n \equiv 3 \pmod 8$, since these discriminants share their local class at $2$.
- **Untwisted factorization ($\Lambda = 1$) and normalization-free ratio law.** For $\Lambda = 1$, $L(f_K, 1) = L(f, 1) L(f \otimes \chi_D, 1)$. For any two fundamental discriminants $D, D' < 0$ in the same local embedding genus at every $q \mid N$, prove the cross-multiplied ratio identity (without dividing by a possibly zero central value):
  $$u_D^2 \sqrt{|D|} \, L(f, 1) L(f \otimes \chi_D, 1) \, |P_{D', 1}(f_B)|^2 = u_{D'}^2 \sqrt{|D'|} \, L(f, 1) L(f \otimes \chi_{D'}, 1) \, |P_{D, 1}(f_B)|^2,$$
  and when $L(f, 1) \ne 0$ and $L(f \otimes \chi_{D'}, 1) \ne 0$, cancel $L(f, 1)$ to obtain
  $$\frac{\sqrt{|D|} \, L(f \otimes \chi_D, 1)}{\sqrt{|D'|} \, L(f \otimes \chi_{D'}, 1)} = \frac{u_{D'}^2 \, |P_{D, 1}(f_B)|^2}{u_D^2 \, |P_{D', 1}(f_B)|^2} = \frac{|a(Y(f_B, 1); T_{\mathrm{prin}}(D))|^2}{|a(Y(f_B, 1); T_{\mathrm{prin}}(D'))|^2}.$$

*Needs:* §§3.1–3.2; GrossZagierAndArithmeticHeights §§6.75, 6.77; ModularForms Layer 7.

**Checks.**

- Normalization check on the $u_D$ cancellation: since $P_{D, 1}(f_B) = 2 u_D \, a(Y(f_B, 1); T_{\mathrm{prin}}(D))$ (§3.1), the factor $u_D^2$ in the denominator of Gross's formula cancels $u_D^2$ in $|P_{D, 1}(f_B)|^2$, leaving the $u_D$-free ratio $|a(Y(f_B, 1); T_{\mathrm{prin}}(D))|^2 / |a(Y(f_B, 1); T_{\mathrm{prin}}(D'))|^2$. At $N = 32$ comparing $D = -3$ ($u_{-3} = 3$) against $D = -11$ ($u_{-11} = 1$), both $L$-values give $\frac{\sqrt{11} L(E_{11}, 1)}{\sqrt{3} L(E_3, 1)} = 1$, and $a(2 Y(f_{32}, 1); T_{\mathrm{prin}}(-3)) = 2$, $a(2 Y(f_{32}, 1); T_{\mathrm{prin}}(-11)) = -2$, so $(-2)^2 / 2^2 = 1$ (omitting $u_D^2$ would give $1/9$).
- Scaling $f_B \mapsto c f_B$ ($c \in \mathbb{C}^\times$) multiplies both $|P_{D, \Lambda}(f_B)|^2$ and $\langle f_B, f_B \rangle_R$ by $|c|^2$, leaving the right-hand side invariant.
- When $L(f, 1) = 0$ (e.g., $f = f_{37a1}$), the identity forces $P_{D, 1}(f_B) = 0$ for every admissible $D < 0$, while allowing $P_{D, \Lambda}(f_B) \ne 0$ for nontrivial $\Lambda$.

### 3.4 Comparison with Waldspurger's period formula and half-integral weight coefficients

Prove the exact dictionary connecting Gross's definite-quaternion central-value formula (§3.3) across all even weights $2k - 2$ ($k \ge 2$) to the two existing Waldspurger interfaces in Tau Ceti:

- **Adelic Waldspurger comparison (all weights $k \ge 2$).** Under `QuaternionicModularForms` §2.5's definite automorphic realization, identify $P_{D, \Lambda}^{(\sigma)}(f_B)$ with the probability-normalized toric period $P_\Lambda(\varphi)$ of `GrossZagierAndArithmeticHeights` §5.3 and match the local constant $c_{\mathrm{loc}}(f, R, D, \Lambda)$ with the local toric bilinear product $\prod_v \alpha_v$ of `GrossZagierAndArithmeticHeights` §§4.7, 5.3–5.5. Deduce Gross's central-value formula for **every** even weight $2k - 2$ ($k \ge 2$):
  $$L(f_K \otimes \Lambda, k - 1) = \frac{2^{4k - 6} \pi^{2k - 2}}{(2k - 4)! \, u_D^2 |D|^{k - 3/2}} \cdot \langle f, f \rangle_{\Gamma_0(N)} \cdot c_{\mathrm{loc}}(f, R, D, \Lambda) \cdot \frac{\bigl|P_{D, \Lambda}^{(\sigma)}(f_B)\bigr|^2}{\langle f_B, f_B \rangle_R},$$
  The archimedean factor is derived here from the local toric integral at $\infty$; it agrees with the general-weight projection constant $2^{4(k - 1) - 1} \pi^{2(k - 1)} / ((2k - 4)! \, |D|^{k - 3/2})$ recorded in `GrossZagierAndArithmeticHeights` §6.69, which that roadmap proves only in weight two and records for higher weight without making it a target, so for $k \ge 3$ nothing is imported from §6.69 beyond this cross-check (the constant is divided by $2 u_D^2$ for the $e_i = 2 w_i$ normalization of $\langle f_B, f_B \rangle_R$, and specializing at $k = 2$ to $4\pi^2 / (u_D^2 \sqrt{|D|})$ in §3.3; Böcherer–Schulze-Pillot 1991, Theorem 3.1; 1997, Theorem 3.5).
- **Half-integral weight ternary theta comparison.** For any Eichler or Pizer order $R$, define the pure-quaternion Gross ternary lattice $R_i^0 := \{ x \in \mathbb{Z} + 2 O_i : \mathrm{trd}(x) = 0 \}$ (rank $3$, positive-definite even quadratic form $\mathrm{nrd}$), prove that its representation number $r_{R_i^0}(|D|)$ equals $\#\mathrm{Emb}(\mathcal{O}_D, O_i)$ for every odd fundamental discriminant $D < 0$ (and explicit $2$-factor for even $D$), so that $\sum_{i=1}^h \frac{f_B(I_i)}{e_i} \Theta_{R_i^0}^{(1)}(z) \in S_{3/2}(\Gamma_0(4N))$ (`HalfIntegralWeightModularForms` §2.2) is a weight-$3/2$ cusp form whose $|D|$-th Fourier coefficient is $a(Y(f_B, 1); T_{\mathrm{prin}}(D)) = \frac{1}{2 u_D} P_{D, 1}(f_B)$, agreeing with `HalfIntegralWeightModularForms` §5.6's Waldspurger theorem.

*Needs:* §§0.4, 3.1, 3.3; GrossZagierAndArithmeticHeights §§4.7, 5.3–5.5; HalfIntegralWeightModularForms §§2.2, 5.6.

**Checks.**

- At $k = 2$, the archimedean factor specializes to $2^{2} \pi^2 / (0! \, u_D^2 \sqrt{|D|}) = 4\pi^2 / (u_D^2 \sqrt{|D|})$, matching §3.3 without discrepancy.
- At $N = 32$ and $n \equiv 3 \pmod 8$, neither of Tunnell's ternary forms is the norm form of a single $R_i^0$. With $A(n)$, $B(n)$ as in §5.3, the counts are related by $A(n) = 2 r_{R_1^0}(n) + 6 r_{R_2^0}(n)$ and $B(n) = 2 r_{R_1^0}(n) + 2 r_{R_2^0}(n)$, so that $\sum_i \frac{f_{32}(I_i)}{e_i} r_{R_i^0}(n) = \frac{1}{2}\bigl(r_{R_1^0}(n) - r_{R_2^0}(n)\bigr) = \frac{1}{4}\bigl(2 B(n) - A(n)\bigr)$, the $n$-th coefficient of $\frac{1}{2}(\Theta_{R_1^0} - \Theta_{R_2^0})$. At $n = 3$: $r_{R_1^0}(3) = 2$, $r_{R_2^0}(3) = 0$, $A(3) = B(3) = 4$. At $n = 11$: $r_{R_1^0}(11) = 0$, $r_{R_2^0}(11) = 2$, $A(11) = 12$, $B(11) = 4$.
- The local toric test-vector pairing vanishes whenever the local root-number / Saito–Tunnell sign fails, matching the non-embeddability of $K_q$ into $B_q$ (`GrossZagierAndArithmeticHeights` §5.4).

### Examples

- Level $11$ ($f_{11}$): $L(f_{11}, 1) \ne 0$, $P_{-7, 1}(f_{11}) \ne 0$, $P_{-8, 1}(f_{11}) \ne 0$.
- Level $32$ ($f_{E_1}$): $P_{-3, 1}(f_{32}) = 6$, $P_{-11, 1}(f_{32}) = -2$, $P_{-19, 1}(f_{32}) = -2$, $P_{-219, 1}(f_{32}) = 0$, matching $L(E_{219}, 1) = 0$.
- Level $37$ ($v_{37a}, v_{37b}$): $P_{D, 1}(v_{37a}) = 0$ for all $D < 0$; $P_{-8, 1}(v_{37b}) = 4 \ne 0$.

### Dependencies

Layers 0–1; QuaternionArithmetic §§6.1–6.4, 7.3; IntegralLattices Layer B; GrossZagierAndArithmeticHeights §§4.7, 5.3–5.5, 6.69, 6.72–6.73, 6.75, 6.77; HalfIntegralWeightModularForms §§2.2, 5.6; ModularForms Layers 6–7; ThetaSeries Layer 7; Tau Ceti `TauCeti.BinaryQuadraticForm.picClass`.

---

## Layer 4: Class-group Bessel averages, Böcherer's conjecture for Yoshida lifts, and the Klein quadric

This layer defines the class-group Bessel averages $B(F, D, \Lambda)$, proves Böcherer–Schulze-Pillot's representation-number factorization and Böcherer's conjecture for all Yoshida lifts, establishes the general Klein-quadric orbital vanishing criterion for rank-$4$ lattices, and proves the level-$37$ orbital Böcherer dichotomy.

### 4.1 Class-group Bessel averages $B(F, D, \Lambda)$ and the representation-number factorization

For a degree-$2$ Siegel modular form $F \in M_k(\Gamma_0^{(2)}(N))$, a negative fundamental discriminant $D < 0$, and a character $\Lambda : \mathrm{Cl}(D) \to \mathbb{C}^\times$, define the **class-group Bessel average** (Böcherer 1986; Böcherer–Schulze-Pillot 1991, §3):
$$B(F, D, \Lambda) := \sum_{[T] \in \mathrm{Cl}(D)} \frac{\Lambda([T])}{w(D)} \, a(F; T),$$
where $[T]$ ranges over the $\mathrm{SL}_2(\mathbb{Z})$-equivalence classes of primitive positive-definite half-integral $2 \times 2$ matrices of discriminant $D = -\det(2T)$ (identified with $\mathrm{Cl}(D) = \mathrm{Pic}(\mathcal{O}_D)$ via `TauCeti.BinaryQuadraticForm.picClass` and represented by primitive elements of `TauCeti.reducedForms D.natAbs`) and $w(D) = \#\mathrm{Aut}_{\mathrm{SL}_2(\mathbb{Z})}(T) = 2 u_D \in \{2, 4, 6\}$. Prove:

- **Well-definedness and basic API.** $a(F; U^\mathsf{T} T U) = a(F; T)$ for all $U \in \mathrm{SL}_2(\mathbb{Z})$ (from scalar weight invariance under $m(U) \in \Gamma_0^{(2)}(N)$), so $B(F, D, \Lambda)$ is independent of class representatives, linear in $F$, and satisfies $B(F, D, \Lambda^{-1}) = B(F, D, \Lambda)$ whenever $a(F; T) = a(F; T^{\mathrm{opp}})$ (in particular, for every Yoshida lift, where $T^{\mathrm{opp}} = \bigl(\begin{smallmatrix} n & -r/2 \\ -r/2 & m \end{smallmatrix}\bigr)$ is $\mathrm{GL}_2(\mathbb{Z})$-conjugate to $T$ and $Y_k(f, g)$ is invariant under $\mathrm{GL}_2(\mathbb{Z})$-conjugation of $T$ when $k$ is even, and changes sign by $(-1)^k$ in general).
- **Fundamental representation-number factorization** (Böcherer–Schulze-Pillot 1991, Theorem 1; 1997, Theorem 3.1). For every pair of right ideal classes $(I_i, I_j)$ of an Eichler or Pizer order $R$, prove that the $\Lambda$-weighted class sum of degree-$2$ representation numbers of $L(I_i, I_j)$ counts pairs of optimal embeddings $(\varphi_1, \varphi_2) \in \mathrm{Emb}(\mathcal{O}_D, O_i) \times \mathrm{Emb}(\mathcal{O}_D, O_j)$ sharing the same local orientation $\sigma \in \Sigma_N(D)$ and intertwined by $I_j I_i^{-1}$, and therefore factors through the free $\mathrm{Cl}(D)$-torsor action of §3.1. Summing over $(i, j)$ yields, for every $f, g \in M_0(R)$ at $k = 2$,
  $$B\bigl(Y(f, g), D, \Lambda\bigr) = \frac{1}{w(D)^2} \sum_{\sigma \in \Sigma_N(D)} P_{D, \Lambda}^{(\sigma)}(f) \, P_{D, \Lambda^{-1}}^{(\sigma)}(g),$$
  and in general weight $k \ge 2$ for $f \in M_{2k-4}(R)$ and $g \in M_0(R)$, the same sum over $\sigma \in \Sigma_N(D)$ multiplied by a nonzero constant $c_k$ depending only on $k$ and on the normalization of the pluriharmonic polynomial fixed in §1.3 (the statement to prove is the existence of such a constant, with $c_2 = 1$; the $|D|^{(k-2)/2}$ scaling of the degree-$(k-2)$ pluriharmonic polynomial is already absorbed into the integral $\varphi(\sqrt{D})$-functional $v_\varphi$ of §3.1). In particular, when $f$ and $g$ are Atkin–Lehner eigenforms at every $q \mid N$: if their signs disagree at some $q \mid N$ then the sum over $\sigma \in \Sigma_N(D)$ cancels to $0$ (recovering §1.4's parity obstruction on every fundamental discriminant); if their signs agree at every $q \mid N$, all $\#\Sigma_N(D) = 2^{\omega(N)}$ summands coincide and
  $$B\bigl(Y(f, g), D, \Lambda\bigr) = \frac{2^{\omega(N)}}{w(D)^2} \, P_{D, \Lambda}^{(+)}(f) \, P_{D, \Lambda^{-1}}^{(+)}(g).$$

*Needs:* §§1.2–1.3, 3.1; IntegralLattices Layer B; Tau Ceti `TauCeti.BinaryQuadraticForm.reducedForms`, `TauCeti.BinaryQuadraticForm.picClass`.

**Checks.**

- Parity check under $T \mapsto T^{\mathrm{opp}}$: for $A = \bigl(\begin{smallmatrix} 1 & 0 \\ 0 & -1 \end{smallmatrix}\bigr) \in \mathrm{GL}_2(\mathbb{Z})$ ($\det A = -1$), a pluriharmonic polynomial of weight $\det^{k-2}$ satisfies $P(X A) = (-1)^{k-2} P(X) = (-1)^k P(X)$, so $a(Y_k(f, g); T^{\mathrm{opp}}) = (-1)^k a(Y_k(f, g); T)$; thus $B(Y_k(f, g), D, 1) = 0$ identically whenever $k$ is odd.
- At $k = 2$, $N = 32$, $D = -3$ ($\omega(32) = 1$, $w(-3) = 6$, $P_{-3, 1}^{(+)}(f_{32}) = 3$, $P_{-3, 1}^{(+)}(1) = 1$): the formula gives $B(Y(f_{32}, 1), -3, 1) = \frac{2}{36} \cdot 3 \cdot 1 = \frac{1}{6}$, so $B(2 Y(f_{32}, 1), -3, 1) = \frac{1}{3} = a(y_{32}; T_{\mathrm{prin}}(-3)) / w(-3) = 2 / 6$.
- At $k = 2$, $N = 37$, $F = Y(v_{37a}, v_{37a})$ ($\omega(37) = 1$, $w(-15) = w(-23) = 2$, so $2^{\omega(37)} / w(D)^2 = \frac{1}{2}$): at $D = -15$, $B(F, -15, \chi) = \frac{1}{2} |P_{-15, \chi}^{(+)}(v_{37a})|^2 = 2$ (giving $|P_{-15, \chi}^{(+)}(v_{37a})|^2 = 4$); at $D = -23$ ($\mathrm{Cl}(-23) \cong \mathbb{Z}/3\mathbb{Z}$), $a(F; (2, 1, 3)) = a(F; (2, -1, 3))$, so $B(F, -23, \omega) = B(F, -23, \omega^2) = \frac{1}{2} |P_{-23, \omega}^{(+)}(v_{37a})|^2 = \frac{3}{2}$ (giving $|P_{-23, \omega}^{(+)}(v_{37a})|^2 = 3 = |1 - \omega|^2$).
- For $h(D) = 1$ (e.g., the nine Heegner discriminants), $\mathrm{Cl}(D)$ has a single class $[T_{\mathrm{prin}}(D)]$ and $B(F, D, 1) = a(F; T_{\mathrm{prin}}(D)) / w(D)$.

### 4.2 Böcherer–Schulze-Pillot's theorem (Böcherer's conjecture for Yoshida lifts)

Combine §4.1 with Gross's formula (§3.3), the all-weight Waldspurger comparison (§3.4), and the spinor $L$-function factorization (§2.2) to prove **Böcherer–Schulze-Pillot's theorem** (1991, Theorem 3.1; 1997, Theorem 3.5), establishing **Böcherer's conjecture** (Böcherer 1986) and its class-character refinement for all scalar Yoshida lifts:

- **Class-character twisted Böcherer formula.** Let $f \in S_{2k-2}^{\mathrm{new}}(\Gamma_0(N))$ and $g \in S_2^{\mathrm{new}}(\Gamma_0(N))$ ($k \ge 2$) be normalized newforms with Jacquet–Langlands transfers $f_B \in S_{2k-4}(R)$ and $g_B \in S_0(R)$ of matching Atkin–Lehner signs at all $q \mid D_B$. For every negative fundamental discriminant $D < 0$ coprime to $N$ satisfying the local embedding conditions and every character $\Lambda : \mathrm{Cl}(D) \to \mathbb{C}^\times$,
  $$\bigl|B(Y_k(f_B, g_B), D, \Lambda)\bigr|^2 = C(f, g, R, D, \Lambda) \, |D|^{k - 1} \, L(f_K \otimes \Lambda, k - 1) \, L(g_K \otimes \Lambda^{-1}, 1),$$
  where $C(f, g, R, D, \Lambda)$ is not an independent unknown: it is the constant obtained by substituting the central-value formula of §§3.3–3.4, once for $f$ and once for $g$, into the factorization of §4.1. It is therefore the product of the two local factors $c_{\mathrm{loc}}$, the two Petersson quotients $\langle f, f \rangle / \langle f_B, f_B \rangle_R$ and $\langle g, g \rangle / \langle g_B, g_B \rangle_R$, the constant $c_k$, and elementary factors in $u_D$, $w(D)$, $2^{\omega(N)}$ and $\pi$; it is positive and depends on $D$ and $\Lambda$ only through $u_D$ and the local classes at $q \mid N$.
- **Untwisted Böcherer conjecture for Yoshida lifts ($\Lambda = 1$).** Specializing to $\Lambda = 1$ and using §2.2's spinor factorization $L(s, Y_k(f_B, g_B), \mathrm{spin}) = L(s, f) L(s - k + 2, g)$, prove
  $$\bigl|B(Y_k(f_B, g_B), D, 1)\bigr|^2 = C(f, g, R, D, 1) \, |D|^{k - 1} \, L\bigl(Y_k(f_B, g_B), \mathrm{spin}, k - 1\bigr) \, L\bigl(Y_k(f_B, g_B) \otimes \chi_D, \mathrm{spin}, k - 1\bigr).$$
- **Diagonal ($f = g$) and Eisenstein ($g = 1$) specializations.**
  1. For $F = Y(f_B, f_B) \in M_2(\Gamma_0^{(2)}(N))$, $B(F, D, \Lambda)$ is a nonnegative real multiple of $|P_{D, \Lambda}(f_B)|^2 \propto \sqrt{|D|} \, L(f_K \otimes \Lambda, 1)$; hence if $L(f, 1) = 0$ then $B(F, D, 1) = 0$ for every admissible $D < 0$, while $B(F, D, \Lambda) \ne 0$ detects $L(f_K \otimes \Lambda, 1) \ne 0$ for $\Lambda \ne 1$.
  2. For $F = Y(f_B, 1) \in S_2(\Gamma_0^{(2)}(N))$, $|a(F; T_{\mathrm{prin}}(D))|^2 \propto \sqrt{|D|} \, L(f, 1) L(f \otimes \chi_D, 1)$.
- **Analytic nonvanishing characterization.** Complete §1.4: for cuspidal newforms $f, g$ with matching Atkin–Lehner signs at $q \mid D_B$, $Y_k(f_B, g_B) \ne 0$ if and only if there exist a fundamental discriminant $D < 0$ and character $\Lambda$ of $\mathrm{Cl}(D)$ with $L(f_K \otimes \Lambda, k - 1) \ne 0$ and $L(g_K \otimes \Lambda^{-1}, 1) \ne 0$ (and locally admissible at $q \mid N$).

*Needs:* §§1.4, 2.2, 3.3–3.4, 4.1.

**Checks.**

- Power of $|D|$: Gross's formula (§3.4) contributes $|D|^{k - 3/2}$ from $f$ and $|D|^{1/2}$ from $g$, whose product is $|D|^{k - 1}$ (at $k = 2$: $|D|^1 = |D|$; in general weight $k$, $|D|^{k - 1}$, matching Böcherer 1986 and Furusawa–Morimoto's $|D|^{k - 1}$ scaling for scalar weight $k$).
- When $L(f, 1) = 0$ or $L(g, 1) = 0$, the untwisted average $B(Y(f_B, g_B), D, 1)$ vanishes for every admissible $D < 0$, while $Y(f_B, g_B)$ itself can remain nonzero through nontrivial characters $\Lambda \ne 1$.
- For odd $k \ge 3$ and $\Lambda = 1$, $B(Y_k(f_B, g_B), D, 1) = 0$ by §4.1's parity check, consistent with the root number $-1$ forcing $L(f, k - 1) L(f \otimes \chi_D, k - 1) L(g, 1) L(g \otimes \chi_D, 1) = 0$ when the signs clash.

### 4.3 The Klein-quadric orbital vanishing criterion

Build the general Plücker / Klein-quadric ($\Lambda^2 \mathbb{Z}^4 \cong \mathbb{Z}^6$) orbital-sum theory for arbitrary positive-definite even rank-$4$ integer lattices:

- **Plücker map, Pfaffian, content, and exterior-square Gram matrix.** Define the Plücker map $\pi : (\mathbb{Z}^4)^2 \to \mathbb{Z}^6$, $\pi(u, v) = (u_i v_j - u_j v_i)_{0 \le i < j \le 3}$ (ordered $(01, 02, 03, 12, 13, 23)$), the Pfaffian $\mathrm{Pf}(p) := p_0 p_5 - p_1 p_4 + p_2 p_3$ cutting out the **Klein quadric** $\{p \in \mathbb{Z}^6 : \mathrm{Pf}(p) = 0\}$, the content $\mathrm{gcd}_6(p) := \gcd(p_0, \dots, p_5) \in \mathbb{N}$, and for any symmetric $4 \times 4$ integer matrix $G$ the exterior-square Gram matrix $\Lambda^2 G \in M_6(\mathbb{Z})$ with entries $(\Lambda^2 G)_{(ij),(kl)} = G_{ik} G_{jl} - G_{il} G_{jk}$.
- **Cauchy–Binet and $\mathrm{SL}_2(\mathbb{Z})$-invariance.** Prove that $\pi(u, v)^\mathsf{T} (\Lambda^2 G) \pi(u, v) = \det \mathrm{Gram}_G(u, v) = -\mathrm{disc}(\mathrm{Gram}_G(u, v))$ and $\pi(\gamma \cdot (u, v)) = \pi(u, v)$ for every $\gamma \in \mathrm{SL}_2(\mathbb{Z})$.
- **Content-dependent fiber theorem.** Prove that $\mathrm{SL}_4(\mathbb{Z})$ acts transitively on nonzero decomposable integral bivectors $\{p \in \mathbb{Z}^6 \setminus \{0\} : \mathrm{Pf}(p) = 0,\; \mathrm{gcd}_6(p) = d\}$ for every $d \ge 1$ (by Smith normal form / unimodular completion); deduce that the number of $\mathrm{SL}_2(\mathbb{Z})$-orbits of pairs $(u, v) \in (\mathbb{Z}^4)^2$ with $\pi(u, v) = p$ depends **only** on $\mathrm{gcd}_6(p)$.
- **Orbital representation sum and general Klein-quadric cancellation theorem.** Let $\mathcal{R}_{\mathrm{even}}(D)$ be the finite set of all Gauss-reduced positive-definite even $2 \times 2$ integer matrices of discriminant $D < 0$ (counting both primitive and imprimitive forms, bijecting with `TauCeti.reducedForms D.natAbs`). Prove by orbit-stabilizer that
  $$\sum_{T \in \mathcal{R}_{\mathrm{even}}(D)} \frac{r_G^{(2)}(T)}{\#\mathrm{Aut}_{\mathrm{SL}_2(\mathbb{Z})}(T)} = \#\Bigl(\mathrm{SL}_2(\mathbb{Z}) \backslash \bigl\{(u, v) \in (\mathbb{Z}^4)^2 : \det \mathrm{Gram}_G(u, v) = -D\bigr\}\Bigr).$$
  Deduce the **Klein-quadric orbital vanishing criterion**: if two positive-definite even $4 \times 4$ integer Gram matrices $G_1, G_2$ admit a **Klein-quadric isometry** — a bijection $\Phi : \mathbb{Z}^6 \simeq \mathbb{Z}^6$ satisfying $\mathrm{Pf}(\Phi p) = \pm \mathrm{Pf}(p)$, $\mathrm{gcd}_6(\Phi p) = \mathrm{gcd}_6(p)$, and $(\Phi p)^\mathsf{T} (\Lambda^2 G_2) (\Phi p) = p^\mathsf{T} (\Lambda^2 G_1) p$ for all $p \in \mathbb{Z}^6$ — then for **every** integer $D < 0$,
  $$\sum_{T \in \mathcal{R}_{\mathrm{even}}(D)} \frac{r_{G_1}^{(2)}(T) - r_{G_2}^{(2)}(T)}{\#\mathrm{Aut}_{\mathrm{SL}_2(\mathbb{Z})}(T)} = 0.$$
  In particular, whenever $D < 0$, $4 \mid D^2 - D$, and $\mathcal{R}_{\mathrm{even}}(D)$ is a singleton $\{2 T_{\mathrm{prin}}(D)\}$, $r_{G_1}^{(2)}(2 T_{\mathrm{prin}}(D)) = r_{G_2}^{(2)}(2 T_{\mathrm{prin}}(D))$.
- **Duality.** Let $\star : \mathbb{Z}^6 \to \mathbb{Z}^6$ be the Hodge star $\star(p_0, p_1, p_2, p_3, p_4, p_5) = (p_5, -p_4, p_3, p_2, -p_1, p_0)$, so that the polar form of $\mathrm{Pf}$ is $(a, b) \mapsto a^\mathsf{T} (\star b)$. Prove that if $G$ is a positive-definite even $4 \times 4$ integer matrix with $\det G = N^2$ and $G^\sharp := N G^{-1}$ is integral and even, then $\Lambda^2(G^\sharp) = \star\, (\Lambda^2 G)\, \star$, and deduce from the cancellation theorem with $\Phi = \star$ that
  $$\sum_{T \in \mathcal{R}_{\mathrm{even}}(D)} \frac{r_G^{(2)}(T)}{\#\mathrm{Aut}_{\mathrm{SL}_2(\mathbb{Z})}(T)} = \sum_{T \in \mathcal{R}_{\mathrm{even}}(D)} \frac{r_{G^\sharp}^{(2)}(T)}{\#\mathrm{Aut}_{\mathrm{SL}_2(\mathbb{Z})}(T)} \qquad \text{for every integer } D < 0.$$
  *Route:* $\mathrm{Pf}(g M g^\mathsf{T}) = \det g \cdot \mathrm{Pf}(M)$ for alternating $M$ polarises to $(\Lambda^2 g)^\mathsf{T} \star (\Lambda^2 g) = \det g \cdot \star$; take $g = G^\sharp$ and multiply on the right by $\Lambda^2 G$, using $\Lambda^2(G^\sharp) \Lambda^2(G) = N^2$.

*Needs:* §0.1; Tau Ceti `TauCeti.BinaryQuadraticForm.reducedForms`, `TauCeti.BinaryQuadraticForm.IsReducedForm`; Mathlib `Matrix.det`, `Matrix.SpecialLinearGroup`.

**Checks.**

- The Pfaffian condition $\mathrm{Pf}(\Phi p) = \pm \mathrm{Pf}(p)$ is essential: an isometry of $\Lambda^2 G_1$ to $\Lambda^2 G_2$ that failed to preserve the Klein quadric $\{\mathrm{Pf} = 0\}$ would not match decomposable bivectors $u \wedge v$.
- The content condition $\mathrm{gcd}_6(\Phi p) = \mathrm{gcd}_6(p)$ is automatic for every $\Phi \in \mathrm{GL}_6(\mathbb{Z})$ (and in particular every signed permutation), and is necessary because the $\mathrm{SL}_2(\mathbb{Z})$-orbit fiber size over $p$ grows with $\mathrm{gcd}_6(p)$ (e.g., $1$ for primitive $p$, $3$ for $\mathrm{gcd}_6(p) = 2$).
- $\star$ is a signed permutation with $\star^2 = 1$ and $\det \star = -1$, and $\mathrm{Pf}(\star p) = \mathrm{Pf}(p)$. A map $\pm \Lambda^2 h$ with $h \in \mathrm{GL}_4(\mathbb{Z})$ that preserves $\mathrm{Pf}$ has determinant $(\det h)^3 = 1$, so $\star$ is not induced by a change of basis of $\mathbb{Z}^4$.
- For the three level-$32$ matrices of §0.3, $32\, G^{-1}$ is integral, even, and isometric to $G$ itself, so the duality gives no relation among them.
- Including imprimitive forms in $\mathcal{R}_{\mathrm{even}}(D)$ is essential: at $D = -12$, $\mathcal{R}_{\mathrm{even}}(-12)$ has cardinality $2$ (the primitive form $(1, 0, 3)$ and the imprimitive form $(2, 2, 2)$), so the singleton corollary applies only when the full set $\mathcal{R}_{\mathrm{even}}(D)$ has cardinality $1$.

### 4.4 Level-37 orbital Böcherer dichotomy ($37\mathrm{a}1$)

Instantiate §4.3 at level $N = 37$ for $G_1 = G_{37, C}$ ($O_2 \subset B_{37,\infty}$) and $G_2 = G_{37, D}$ ($I_{23}$), setting $c_{37a}(T) := \frac{1}{2}(r_{G_{37, C}}^{(2)}(T) - r_{G_{37, D}}^{(2)}(T))$ (the Fourier coefficient of $Y(v_{37a}, v_{37a})$):

- **Explicit level-$37$ Klein signed-permutation isometry.** Prove that $\Phi_{37}(p_0, p_1, p_2, p_3, p_4, p_5) := (p_0, p_2, -p_4, p_1, -p_3, p_5)$ preserves $\mathrm{Pf}$ and $\mathrm{gcd}_6$ and satisfies $(\Phi_{37} p)^\mathsf{T} (\Lambda^2 G_{37, D}) (\Phi_{37} p) = p^\mathsf{T} (\Lambda^2 G_{37, C}) p$ identically on $\mathbb{Z}^6$.
- **$G_{37, D}$ is the rescaled dual of $G_{37, C}$.** Prove that $G_{37, D} = h^\mathsf{T} (37\, G_{37, C}^{-1})\, h$ for the signed permutation matrix $h$ with rows $(0, 0, 0, -1)$, $(0, 0, -1, 0)$, $(-1, 0, 0, 0)$, $(0, 1, 0, 0)$, so that the identity for $\Phi_{37}$ is the duality of §4.3 followed by a change of basis: $\Phi_{37} = -(\Lambda^2 h)^{-1} \circ \star$.
- **Universal untwisted orbital vanishing and Heegner consequences.** Deduce from §4.3 that for **every** $D < 0$,
  $$\sum_{T \in \mathcal{R}_{\mathrm{even}}(D)} \frac{c_{37a}(T)}{\#\mathrm{Aut}_{\mathrm{SL}_2(\mathbb{Z})}(T)} = 0,$$
  that $c_{37a}(2 T_{\mathrm{prin}}(D)) = 0$ whenever $\#\mathcal{R}_{\mathrm{even}}(D) = 1$, and that $c_{37a}(2 T_{\mathrm{prin}}(D)) = 0$ across all nine Heegner discriminants $D \in \{-3, -4, -7, -8, -11, -19, -43, -67, -163\}$ (at these nine discriminants both $r_{G_{37, C}}^{(2)}$ and $r_{G_{37, D}}^{(2)}$ vanish at $2 T_{\mathrm{prin}}(D)$, so the coefficient is $0 - 0$; the vanishing of the orbital sums for every $D$ is what §4.2 predicts from $L(37\mathrm{a}1, 1) = 0$).
- **Nontrivial class-character nonvanishing (the rank-$1$ dichotomy).** Contrast universal untwisted vanishing with explicit character-weighted nonvanishing:
  1. at $D = -15$: $\mathcal{R}_{\mathrm{even}}(-15) = \bigl\{\bigl(\begin{smallmatrix} 2 & 1 \\ 1 & 8 \end{smallmatrix}\bigr),\, \bigl(\begin{smallmatrix} 4 & 1 \\ 1 & 4 \end{smallmatrix}\bigr)\bigr\}$ and the genus-character $(+1, -1)$-weighted average equals $2 \ne 0$;
  2. at $D = -23$: $\mathcal{R}_{\mathrm{even}}(-23) = \bigl\{\bigl(\begin{smallmatrix} 2 & 1 \\ 1 & 12 \end{smallmatrix}\bigr),\, \bigl(\begin{smallmatrix} 4 & 1 \\ 1 & 6 \end{smallmatrix}\bigr),\, \bigl(\begin{smallmatrix} 4 & -1 \\ -1 & 6 \end{smallmatrix}\bigr)\bigr\}$ and the cubic-character $(1, \omega, \omega^2)$-weighted average equals $\frac{3}{2} \ne 0$ for every $\omega \in \mathbb{C}$ with $1 + \omega + \omega^2 = 0$.

*Needs:* §§0.3, 4.2–4.3.

**Checks.**

- $\Phi_{37}$ preserves $\mathrm{Pf}$: $p_0 p_5 - p_2 (-p_3) + (-p_4) p_1 = p_0 p_5 - p_1 p_4 + p_2 p_3 = \mathrm{Pf}(p)$.
- $37\, G_{37, C}^{-1} = \begin{pmatrix} 20 & -2 & 0 & -1 \\ -2 & 6 & -1 & -2 \\ 0 & -1 & 4 & 1 \\ -1 & -2 & 1 & 4 \end{pmatrix}$, with diagonal $(20, 6, 4, 4)$, a permutation of the diagonal $(4, 4, 6, 20)$ of $G_{37, D}$; $\det h = 1$.
- $G_{37, C}$ is not isometric to $37\, G_{37, C}^{-1}$: the first has two vectors of norm $2$ and the second has none.
- At $D = -15$ ($\#\mathrm{Aut}_{\mathrm{SL}_2(\mathbb{Z})} = 2$ for both classes), the untwisted sum $c_{37a}(2, 1, 8)/2 + c_{37a}(4, 1, 4)/2 = 0$ while the twisted difference $c_{37a}(2, 1, 8)/2 - c_{37a}(4, 1, 4)/2 = 2$, forcing $c_{37a}(2, 1, 8) = 2$ and $c_{37a}(4, 1, 4) = -2$.
- At $D = -23$ ($\#\mathrm{Aut}_{\mathrm{SL}_2(\mathbb{Z})} = 2$ for all three classes), $c_{37a}(4, 1, 6) = c_{37a}(4, -1, 6)$ and the untwisted sum is $0$ while the $(1, \omega, \omega^2)$ sum is $\frac{3}{2}$, forcing $c_{37a}(2, 1, 12) = 2$ and $c_{37a}(4, \pm 1, 6) = -1$ (check: $\frac{2}{2} + (\omega + \omega^2)(-\frac{1}{2}) = 1 + \frac{1}{2} = \frac{3}{2}$).

### Examples

- Level $37$: universal untwisted vanishing for every $D < 0$ via $\Phi_{37}$, principal vanishing at all nine Heegner discriminants, and twisted evaluations $B = 2$ at $D = -15$ and $B = 3/2$ at $D = -23$.

### Dependencies

Layers 0–3; IntegralLattices Layer B; Tau Ceti `TauCeti.BinaryQuadraticForm.reducedForms`, `TauCeti.BinaryQuadraticForm.IsReducedForm`, `TauCeti.BinaryQuadraticForm.picClass`; Mathlib `Matrix.det`, `Matrix.SpecialLinearGroup`.

---

## Layer 5: Birch–Stephens root numbers and Tunnell's congruent-number criterion

This layer develops the congruent-number elliptic curves $E_n : y^2 = x^3 - n^2 x$, proves Birch–Stephens's exact conductors, functional equations, and root numbers for all squarefree $n \ge 1$, proves Tunnell's unconditional central $L$-value formulas for all odd and even squarefree $n$, links the $n \equiv 3 \pmod 8$ branch directly to the level-$32$ Yoshida–Böcherer theory, and proves Tunnell's congruent-number criterion.

### 5.1 Congruent-number elliptic curves $E_n$: torsion, rank equivalence, and Fermat's case $n = 1$

For $n \in \mathbb{N}$ ($n \ge 1$), define `IsCongruentNumber n` to mean that there exist $a, b, c \in \mathbb{Q}$ with $a^2 + b^2 = c^2$ and $a b / 2 = n$ (equivalently with $a, b, c \in \mathbb{Q}_{>0}$), and let $E_n : y^2 = x^3 - n^2 x$ (`WeierstrassCurve.shortCurve (-(n : ℚ)^2) 0`, matching `CMRankZeroConverse` §5.2's `congruentTwist`). Prove:

- **Basic model invariants and CM.** $E_n$ has discriminant $\Delta(E_n) = 64 n^6 \ne 0$, $j(E_n) = 1728$, complex multiplication by $\mathbb{Z}[i]$ over $\mathbb{Q}(i)$, and $E_{-n} = E_n$ (so $E_n$ is the quadratic twist of $E_1$ by both $n$ and $-n$).
- **Torsion and Mordell–Weil rank equivalence.** For every $n \ge 1$, every rational torsion point $P \in E_n(\mathbb{Q})_{\mathrm{tors}}$ satisfies $2 P = O$ ($E_n(\mathbb{Q})_{\mathrm{tors}} = \{O, (0, 0), (n, 0), (-n, 0)\} \cong (\mathbb{Z}/2\mathbb{Z})^2$), and
  $$\mathrm{IsCongruentNumber}(n) \iff \mathrm{rank}_{\mathbb{Z}}\, E_n(\mathbb{Q}) \ne 0$$
  (equivalently, $E_n(\mathbb{Q})$ contains a point with $y \ne 0$, via $(a, b, c) \mapsto \bigl((c/2)^2,\, c(b^2 - a^2)/8\bigr)$ and the $2$-duplication inverse).
- **Fermat's descent and unconditional rank-$0$ BSD for $E_1$.** Prove Fermat's fourth-power theorem ($\nexists u, v, w \in \mathbb{N}_{>0},\; u^4 - v^4 = w^2$), deduce $\neg \mathrm{IsCongruentNumber}(1)$ and $\mathrm{rank}_{\mathbb{Z}}\, E_1(\mathbb{Q}) = 0$, evaluate $L(E_1, 1) = \omega_1 / 4 \ne 0$ (where $\omega_1 = \int_1^\infty \frac{dx}{\sqrt{x^3 - x}} = \frac{\Gamma(1/4)^2}{2\sqrt{2\pi}}$), and conclude that the BSD rank clause $\mathrm{ord}_{s=1} L(E_1, s) = \mathrm{rank}_{\mathbb{Z}}\, E_1(\mathbb{Q}) = 0$ holds unconditionally.

*Needs:* EllipticCurves Layers 5–6; EllipticCurveModularity Layer R29.6; Tau Ceti `WeierstrassCurve.shortCurve`, `WeierstrassCurve.quadraticTwist`.

**Checks.**

- At $n = 6$, the $3$-$4$-$5$ right triangle maps to $(25/4, 35/8) \in E_6(\mathbb{Q})$ (check: $(35/8)^2 = 1225/64$ and $(25/4)^3 - 36(25/4) = (15625 - 14400)/64 = 1225/64$).
- At $n = 5$, the $3/2$-$20/3$-$41/6$ right triangle maps to $(1681/144, 62279/1728)$ (and $(-4, 6) \in E_5(\mathbb{Q})$ has $y = 6 \ne 0$, giving $2(-4, 6) = (1681/144, \dots)$).
- At $n = 0$, $\Delta(E_0) = 0$ is singular, so the hypothesis $n \ge 1$ is essential.

### 5.2 Birch–Stephens (1966) conductors, functional equations, and root numbers for all squarefree $E_n$

Prove the exact analytic-continuation, conductor, and global root-number theorems of Birch–Stephens (1966) and Atkin–Li (1978) for **all** positive squarefree $n \ge 1$:

- **Modular and Hecke-Grössencharakter attachment.** Identify the newforms of $E_1$ and $E_2$ as $f_{E_1}(z) = \eta(4z)^2 \eta(8z)^2 \in S_2(\Gamma_0(32))$ (Fricke eigenvalue $-1$, root number $+1$) and $f_{E_2} = f_{E_1} \otimes \chi_8 \in S_2(\Gamma_0(64))$ (Fricke eigenvalue $-1$, root number $+1$). For odd squarefree $n \ge 1$, set $D_n := (-1)^{(n-1)/2} n \equiv 1 \pmod 4$ (an odd fundamental discriminant coprime to $32$) and identify $f_{E_n}$ with the primitive twist $f_{E_1} \otimes \chi_{D_n}$; for even squarefree $n = 2m$ ($m$ odd squarefree), set $D_m := (-1)^{(m-1)/2} m \equiv 1 \pmod 4$ (coprime to $64$) and identify $f_{E_n}$ with $f_{E_2} \otimes \chi_{D_m}$. Compare with the attached algebraic Hecke Grössencharakter $\psi_n$ of $\mathbb{Q}(i)$ (`LFunctions` Layer 6).
- **Atkin–Li coprime quadratic-twist root-number formula.** Prove (Atkin–Li 1978, Theorem 4.1; Miyake Theorem 4.3.13): if $f \in S_2^{\mathrm{new}}(\Gamma_0(M))$ is a newform with trivial nebentypus and global root number $w(f) \in \{\pm 1\}$ and $\chi_D$ is a primitive quadratic character of conductor $|D|$ coprime to $M$, then $f \otimes \chi_D$ is a newform of exact level $M D^2$ and global root number $w(f \otimes \chi_D) = w(f) \, \chi_D(-M)$.
- **Birch–Stephens theorem for all squarefree $E_n$.** Deduce for every positive squarefree $n \ge 1$:
  1. **Exact conductor:** $N(E_n) = 32 n^2$ if $n$ is odd, and $N(E_n) = 16 n^2 = 64 (n/2)^2$ if $n$ is even.
  2. **Entire continuation and functional equation:** $\Lambda(E_n, s) := N(E_n)^{s/2} (2\pi)^{-s} \Gamma(s) L(E_n, s)$ extends to an entire function on $\mathbb{C}$ satisfying $\Lambda(E_n, 2 - s) = w(E_n) \, \Lambda(E_n, s)$, with global root number
     $$w(E_n) = \begin{cases} +1 & \text{if } n \equiv 1, 2, 3 \pmod 8, \\ -1 & \text{if } n \equiv 5, 6, 7 \pmod 8. \end{cases}$$
  3. **Parity central vanishing:** for every squarefree $n \equiv 5, 6, 7 \pmod 8$, $L(E_n, 1) = 0$ unconditionally (with odd analytic order at $s = 1$).
  4. **Signed-discriminant compatibility:** since $E_{-n} = E_n$, the functional equation and root number extend verbatim to all negative squarefree twists and all fundamental discriminants via `CMRankZeroConverse` §5.4's scaling isomorphism.

*Needs:* §5.1; EllipticCurveModularity Layer R29.6; ModularForms §§0.2, 6.1, 7.1–7.2, 9.2; LFunctions Layer 6; Tau Ceti `TauCeti.kroneckerChar`, `CuspForm.frickeCompletedL_functional_equation`.

**Checks.**

- Exact conductors: $N(E_1) = 32$, $N(E_2) = 64$, $N(E_3) = 288$, $N(E_5) = 800$, $N(E_6) = 576$, $N(E_7) = 1568$ (notice $N(E_2) = 64 = 16 \cdot 2^2$, not $32 \cdot 2^2 = 128$, because $\mathbb{Q}(\zeta_8)/\mathbb{Q}(i)$ has conductor $(1 + i)^4$ of norm $16$ and $4 \cdot 16 = 64$).
- Atkin–Li evaluation at $M = 32$: $\chi_{D_n}(-32) = \chi_{D_n}(-1) \chi_{D_n}(2)^5$ gives $(+1)(+1) = +1$ for $n \equiv 1 \pmod 8$, $(-1)(-1) = +1$ for $n \equiv 3 \pmod 8$, $(+1)(-1) = -1$ for $n \equiv 5 \pmod 8$, and $(-1)(+1) = -1$ for $n \equiv 7 \pmod 8$.
- Atkin–Li evaluation at $M = 64$: $\chi_{D_m}(-64) = \chi_{D_m}(-1) \chi_{D_m}(2)^6 = \mathrm{sign}(D_m)$ gives $+1$ for $m \equiv 1 \pmod 4$ ($n \equiv 2 \pmod 8$) and $-1$ for $m \equiv 3 \pmod 4$ ($n \equiv 6 \pmod 8$).
- Squarefree residues $0, 4 \pmod 8$ do not occur; omitting the `Squarefree n` hypothesis would assign the wrong conductor to $E_4 \cong E_1$ ($N = 32$, not $16 \cdot 16 = 256$).

### 5.3 Tunnell's (1983) central $L$-value formulas for all squarefree $n$ (odd and even)

Define the four ternary quadratic-form representation counts over $\mathbb{Z}^3$:
$$A(n) := \#\{(x, y, z) \in \mathbb{Z}^3 : 2x^2 + y^2 + 8z^2 = n\}, \qquad B(n) := \#\{(x, y, z) \in \mathbb{Z}^3 : 2x^2 + y^2 + 32z^2 = n\},$$
$$C(n) := \#\{(x, y, z) \in \mathbb{Z}^3 : 4x^2 + y^2 + 8z^2 = n/2\}, \qquad D(n) := \#\{(x, y, z) \in \mathbb{Z}^3 : 4x^2 + y^2 + 32z^2 = n/2\}.$$
Construct Tunnell's two weight-$3/2$ cusp eigenforms $g_1 \in S_{3/2}(\Gamma_0(128))$ and $g_2 \in S_{3/2}(\Gamma_0(128), \chi_2)$, $\chi_2 = \bigl(\tfrac{2}{\cdot}\bigr)$ (Tunnell 1983: $g_1(z) = \eta(8z)\eta(16z)\theta_2(z)$ and $g_2(z) = \eta(8z)\eta(16z)\theta_4(z)$ with $\theta_m(z) = \sum_{k \in \mathbb{Z}} q^{m k^2}$, expressed equivalently as explicit differences of ternary lattice theta series via `ThetaSeries` Layer 7 and `HalfIntegralWeightModularForms` §§2.2, 3.4) whose Shimura lifts (`HalfIntegralWeightModularForms` §1.3) are $f_{E_1}$ and $f_{E_2}$ respectively. `HalfIntegralWeightModularForms` §5.6 states Waldspurger's theorem for trivial character, which covers $g_1$ and odd $n$; for $g_2$ and even $n$ the version with character $\chi_2$ (Waldspurger 1981, Théorème 1; Tunnell 1983, Theorem 3) is needed and is a target of this section. Applying Waldspurger's theorem in these two forms (together with §3.4) and pinning the constants on $n = 1, 2, 3$ (together with §5.2 for $n \equiv 5, 6, 7 \pmod 8$), prove **Tunnell's unconditional central $L$-value formulas** for **every** squarefree $n \ge 1$:

- **Odd squarefree $n \ge 1$:**
  $$L(E_n, 1) = \frac{\omega_1}{16 \sqrt{n}} \, \bigl(2 B(n) - A(n)\bigr)^2, \qquad \text{equivalently } \frac{\sqrt{n} \, L(E_n, 1)}{L(E_1, 1)} = \frac{\bigl(2 B(n) - A(n)\bigr)^2}{4}.$$
- **Even squarefree $n \ge 2$:**
  $$L(E_n, 1) = \frac{\omega_1}{8 \sqrt{n}} \, \bigl(2 D(n) - C(n)\bigr)^2, \qquad \text{equivalently } \frac{\sqrt{n} \, L(E_n, 1)}{\sqrt{2} \, L(E_2, 1)} = \frac{\bigl(2 D(n) - C(n)\bigr)^2}{4}.$$
- **Unconditional central vanishing criterion.** For every squarefree $n \ge 1$:
  - if $n$ is odd, $L(E_n, 1) = 0 \iff A(n) = 2 B(n)$;
  - if $n$ is even, $L(E_n, 1) = 0 \iff C(n) = 2 D(n)$.

*Needs:* §§3.4, 5.1–5.2; HalfIntegralWeightModularForms §§1.3, 2.2, 3.4, 5.6; ThetaSeries Layer 7.

**Checks.**

- $n = 1$: $A(1) = B(1) = 2$, $2 B(1) - A(1) = 2$, giving $L(E_1, 1) = \frac{\omega_1}{16} \cdot 4 = \frac{\omega_1}{4} \ne 0$.
- $n = 2$: $C(2) = D(2) = 2$, $2 D(2) - C(2) = 2$, giving $L(E_2, 1) = \frac{\omega_1}{8\sqrt{2}} \cdot 4 = \frac{\omega_1}{2\sqrt{2}} = \sqrt{2} \, L(E_1, 1) \ne 0$.
- $n = 3$: $A(3) = B(3) = 4$, $2 B(3) - A(3) = 4$, giving $\frac{\sqrt{3} L(E_3, 1)}{L(E_1, 1)} = \frac{16}{4} = 4$ (and hence $\frac{\sqrt{n} L(E_n, 1)}{\sqrt{3} L(E_3, 1)} = \frac{(2 B(n) - A(n))^2}{16}$ for all odd squarefree $n$).
- $n \equiv 5, 7 \pmod 8$: $2x^2 + y^2 + 8z^2 \equiv 1, 3 \pmod 8$ for odd $y$, so $A(n) = B(n) = 0$ identically; $n \equiv 6 \pmod 8$: $n/2 \equiv 3 \pmod 4$, while $4x^2 + y^2 + 8z^2 \equiv 0, 1 \pmod 4$, so $C(n) = D(n) = 0$ identically; both match §5.2's root-number vanishing $L(E_n, 1) = 0$.
- $n = 41 \equiv 1 \pmod 8$: $A(41) = 32$, $B(41) = 16$, $2 B(41) - A(41) = 0$; $n = 34 \equiv 2 \pmod 8$: $C(34) = 8$, $D(34) = 4$, $2 D(34) - C(34) = 0$; $n = 219 \equiv 3 \pmod 8$: $A(219) = 48$, $B(219) = 24$, $2 B(219) - A(219) = 0$.

### 5.4 Level-32 Yoshida–Böcherer bridge and Tunnell's congruent-number criterion

Unify the level-$32$ definite-quaternion Yoshida–Böcherer construction with Tunnell's congruent-number theorem:

- **Level-$32$ Yoshida genus-two birth and principal Gram-count identity.** For the explicit all-genera quaternary theta combination $y_{32}^{(g)}(Z) := \frac{1}{6}(\Theta_{R_1}^{(g)}(Z) - 3 \Theta_{R_2}^{(g)}(Z) + 2 \Theta_{I_{12}}^{(g)}(Z))$ (§0.3, §1.2, equal to $2 Y(f_{32}, 1)$ at $g = 2$), with genus-$2$ Gram-count coefficient $c_{32}(T) := \frac{1}{6}(r_{R_1}^{(2)}(T) - 3 r_{R_2}^{(2)}(T) + 2 r_{I_{12}}^{(2)}(T))$, prove:
  1. $y_{32}^{(0)} = 0$, $y_{32}^{(1)} = 0$ identically on $\mathbb{H}_1$, $y_{32}^{(g+1)}(\mathrm{diag}(Z, i t)) \to y_{32}^{(g)}(Z)$ as $t \to +\infty$ in every degree $g \ge 0$ (hence $\Phi(y_{32}^{(2)}) = 0$), and $y_{32}^{(2)} \ne 0$ on $\mathbb{H}_2$;
  2. for every squarefree $n \equiv 3 \pmod 8$, $2 c_{32}(2 T_{\mathrm{prin}}(-n)) = 2 B(n) - A(n)$, and
     $$\frac{\sqrt{n} \, L(E_n, 1)}{\sqrt{3} \, L(E_3, 1)} = \frac{c_{32}\bigl(2 T_{\mathrm{prin}}(-n)\bigr)^2}{4}, \qquad L(E_n, 1) = 0 \iff c_{32}\bigl(2 T_{\mathrm{prin}}(-n)\bigr) = 0.$$
- **Tunnell's congruent-number criterion (1983) for all squarefree $n \ge 1$.**
  1. **Unconditional necessary condition** (via Gross–Zagier–Kolyvagin / Coates–Wiles from `ArithmeticStatisticsPartVI` Layer 4: $L(E_n, 1) \ne 0 \implies \mathrm{rank}_{\mathbb{Z}}\, E_n(\mathbb{Q}) = 0$): if $n \ge 1$ is a squarefree congruent number, then $A(n) = 2 B(n)$ when $n$ is odd, and $C(n) = 2 D(n)$ when $n$ is even (in particular, $n = 1, 2, 3, 11, 19$ are unconditionally non-congruent).
  2. **Conditional BSD rank-clause equivalence.** Let `BSDRankClause E_n` denote the hypothesis that every entire continuation $F$ of $L(E_n, s)$ satisfies $\mathrm{ord}_{s=1} F = \mathrm{rank}_{\mathbb{Z}}\, E_n(\mathbb{Q})$ (requiring neither finiteness of $\Sha(E_n/\mathbb{Q})$ nor the BSD leading-term formula). Assuming `BSDRankClause E_n`:
     - for every odd squarefree $n \ge 1$, $\mathrm{IsCongruentNumber}(n) \iff A(n) = 2 B(n)$ (and for $n \equiv 3 \pmod 8$, $\iff c_{32}(2 T_{\mathrm{prin}}(-n)) = 0$);
     - for every even squarefree $n \ge 2$, $\mathrm{IsCongruentNumber}(n) \iff C(n) = 2 D(n)$.
  3. **Unconditional witness at $n = 219$.** Prove unconditionally that $219 = 3 \cdot 73 \equiv 3 \pmod 8$ is a congruent number, $\mathrm{rank}_{\mathbb{Z}}\, E_{219}(\mathbb{Q}) \ne 0$, $A(219) = 48 = 2 \cdot 24 = 2 B(219)$, $c_{32}(2 T_{\mathrm{prin}}(-219)) = 0$, and $L(E_{219}, 1) = 0$.

*Needs:* §§0.3, 1.4, 3.3, 4.2, 5.1, 5.3; ArithmeticStatisticsPartVI Layer 4.

**Checks.**

- For $n = 3, 11, 19$: $c_{32}(2 T_{\mathrm{prin}}(-n)) = 2, -2, -2 \ne 0$, $2 B(n) - A(n) = 4, -4, -4 \ne 0$, and $L(E_n, 1) \ne 0$ unconditionally.
- For $n = 219$: $w(E_{219}) = +1$ (so parity alone does NOT force $L(E_{219}, 1) = 0$), yet $A(219) = 48 = 2 B(219)$ and $c_{32}(2 T_{\mathrm{prin}}(-219)) = 0$ force $L(E_{219}, 1) = 0$ unconditionally, matching $\mathrm{rank}\, E_{219}(\mathbb{Q}) \ge 1$.
- Notice that `BSDRankClause E_n` requires only the vanishing order at $s = 1$; full BSD (finiteness of $\Sha$ and the regulator-period leading term) is never assumed.

### Examples

- Odd squarefree $n$: $n = 1$ ($A = B = 2$, non-congruent), $n = 3$ ($A = B = 4$, non-congruent), $n = 5, 7$ ($A = B = 0$, $w = -1$, congruent), $n = 11, 19$ ($A = 12, B = 4$, non-congruent), $n = 41$ ($A = 32, B = 16$, $w = +1$, congruent), $n = 219$ ($A = 48, B = 24$, $w = +1$, congruent).
- Even squarefree $n$: $n = 2$ ($C = D = 2$, non-congruent), $n = 6$ ($C = D = 0$, $w = -1$, congruent), $n = 10$ ($C = D = 4$, non-congruent), $n = 34$ ($C = 8, D = 4$, $w = +1$, congruent).

### Dependencies

Layers 0–4; EllipticCurves Layers 5–6; EllipticCurveModularity Layer R29.6; ModularForms §§0.2, 6.1, 7.1–7.2, 9.2; LFunctions Layer 6; HalfIntegralWeightModularForms §§1.3, 2.2, 3.4, 5.6; ThetaSeries Layer 7; ArithmeticStatisticsPartVI Layer 4; Tau Ceti `WeierstrassCurve.shortCurve`, `WeierstrassCurve.quadraticTwist`, `TauCeti.kroneckerChar`, `CuspForm.frickeCompletedL_functional_equation`.

---

## Worked examples

Every numerical invariant below serves as an acceptance check for the corresponding layer:

| Setting | Invariants and verified values |
|---|---|
| Level $11$ ($B_{11,\infty}$, maximal order) | $h = 2$, $t = 2$, $(e_1, e_2) = (4, 6)$, mass $5/12$; $f_{11} = (2, -3)$ matches $\eta(z)^2 \eta(11z)^2$; $Y(f_{11}, 1) \in S_2(\Gamma_0^{(2)}(11))$ is nonzero with $\lambda(T(2)) = 1$, $\lambda(T(3)) = 3$, $\lambda(T(5)) = 7$ and $L^{11}(s, Y(f_{11}, 1), \mathrm{spin}) = \zeta^{11}(s)\zeta^{11}(s - 1) L^{11}(s, f_{11})$. |
| Level $32$ ($B_{2,\infty}$, Pizer orders $R_1, R_2$) | $D = 2$, $p = 2, r = 2, M = 1$, $\mathrm{discrd} = 32$, index $16$ in Hurwitz $O_H$; $h = 2$, $(e_1, e_2) = (6, 2)$, mass $1/6 + 1/2 = 2/3$; $\det G_{32, R_1} = \det G_{32, R_2} = \det G_{32, I_{12}} = 1024 = 32^2$; $y_{32}^{(g)} = \frac{1}{6}(\Theta_{R_1}^{(g)} - 3\Theta_{R_2}^{(g)} + 2\Theta_{I_{12}}^{(g)}) = 2 Y(f_{32}, 1)$ vanishes for $g = 0, 1$, is nonzero on $\mathbb{H}_2$, and satisfies $c_{32}(2 T_{\mathrm{prin}}(-n)) = 2, -2, -2, 0$ at $n = 3, 11, 19, 219$. |
| Level $37$ ($B_{37,\infty}$, maximal order, $37\mathrm{a}1$) | $h = 3$, $t = 2$, $(e_1, e_2, e_3) = (2, 2, 2)$, mass $3/2$; $T(2) = \bigl(\begin{smallmatrix} 1 & 1 & 1 \\ 1 & 0 & 2 \\ 1 & 2 & 0 \end{smallmatrix}\bigr)$; $W_{37}$ fixes $v_E, v_{37b}$ and negates $v_{37a} = (0, 1, -1)$; $Y(v_{37a}, 1) = Y(v_{37a}, v_{37b}) = 0$, while $Y(v_{37a}, v_{37a}) = \frac{1}{2}(\Theta_{O_2}^{(2)} - \Theta_{I_{23}}^{(2)})$ has universal untwisted orbital vanishing $\forall D < 0$ via $\Phi_{37}$, principal vanishing across all nine Heegner discriminants $\{-3, -4, -7, -8, -11, -19, -43, -67, -163\}$, and twisted evaluations $B = 2$ at $D = -15$ and $B = 3/2$ at $D = -23$. |
| Congruent-number curves $E_n$ ($n$ odd) | Conductors $N(E_n) = 32 n^2$; root numbers $+1$ ($n \equiv 1, 3 \pmod 8$) and $-1$ ($n \equiv 5, 7 \pmod 8$); $(n, A, B, 2B - A, w)$: $(1, 2, 2, 2, +1)$, $(3, 4, 4, 4, +1)$, $(5, 0, 0, 0, -1)$, $(7, 0, 0, 0, -1)$, $(11, 12, 4, -4, +1)$, $(17, 16, 4, -8, +1)$, $(19, 12, 4, -4, +1)$, $(41, 32, 16, 0, +1)$, $(219, 48, 24, 0, +1)$; $L(E_1, 1) = \omega_1 / 4$, $\sqrt{3} L(E_3, 1) / L(E_1, 1) = 4$, $\sqrt{11} L(E_{11}, 1) / (\sqrt{3} L(E_3, 1)) = 1$. |
| Congruent-number curves $E_n$ ($n$ even) | Conductors $N(E_n) = 16 n^2 = 64 (n/2)^2$; root numbers $+1$ ($n \equiv 2 \pmod 8$) and $-1$ ($n \equiv 6 \pmod 8$); $(n, C, D, 2D - C, w)$: $(2, 2, 2, 2, +1)$, $(6, 0, 0, 0, -1)$, $(10, 4, 4, 4, +1)$, $(34, 8, 4, 0, +1)$; $\sqrt{2} L(E_2, 1) / L(E_1, 1) = 2$, $\sqrt{10} L(E_{10}, 1) / (\sqrt{2} L(E_2, 1)) = 4$. |

---

## Downstream consumers

- **`SiegelModularForms`**: directly answers that roadmap's *"Not owned here"* boundary for Yoshida lifts as constructions (beyond the type letter `Y`) and Böcherer's conjecture (for Yoshida lifts), consuming `SiegelModularForms` Layers 0–3, 5, 7, and 8 without modifying them.
- **`CMRankZeroConverse`**: Layer 5 (§5.2) proves the exact Birch–Stephens root numbers $w(E_n) = +1$ for $n \equiv 1, 2, 3 \pmod 8$ and $w(E_n) = -1$ for $n \equiv 5, 6, 7 \pmod 8$ (and all signed fundamental discriminants via $E_{-n} = E_n$), discharging the congruent-number root-number input needed by `CMRankZeroConverse` §§5.3–5.4 for the exact half-density nonvanishing theorems.
- **`SelmerIwasawaCohomology`**: §5.2 matches the global root numbers $w(E_n)$ against the two-primary Selmer corank parity signs of `SelmerIwasawaCohomology` §4.29, yielding the unconditional $2$-parity conjecture for all congruent-number curves $E_n$.
- **Future non-lift Böcherer / Gan–Gross–Prasad roadmaps**: Layer 4's class-group Bessel average interface $B(F, D, \Lambda)$ and the general Klein-quadric orbital-sum API (§4.3) provide the classical degree-$2$ Bessel and rank-$4$ lattice scaffolding onto which non-lift $\mathrm{GSp}_4$ Böcherer formulas (Furusawa–Morimoto, Dickson–Pitale–Saha–Schmidt) can plug directly.

---

## Scope and ownership

### Owned here

- Definite quaternary connecting-ideal norm lattices $L(I, J)$, their conjugation isometry, and the norm-$1$ / principal-matrix embedding lemmas (Layer 0).
- Pizer orders of non-squarefree reduced discriminant $D p^{2r} M$ ($r \ge 1$), their local unit indices, mass formula, local optimal embedding counts, class number formula, and Brandt–Hecke / Jacquet–Langlands realization, together with the explicit level-$32$ and level-$37$ Gram-matrix models (Layer 0).
- Degree-$g$ Siegel theta series of definite quaternion ideals, scalar weight-$2$ and higher-weight pluriharmonic Yoshida lifts $Y_k(f, g)$ ($k \ge 2$), $\Phi$-cuspidality, and Atkin–Lehner parity / nonvanishing criteria (Layer 1).
- Good-prime Hecke equivariance of $Y_k(f, g)$ on $\Gamma_0^{(2)}(N)$, Satake parameters, and spinor $L$-function factorization $L^N(s, Y_k(f, g), \mathrm{spin}) = L^N(s, f) L^N(s - k + 2, g)$ (Layer 2).
- Gross's definite-quaternion embedding vectors $e_{D, A}$, height pairings, composite and Pizer-level Rankin–Selberg trace factorization at $s = 1$, Gross's central-value formula, and its comparison with adelic and half-integral weight Waldspurger formulas (Layer 3).
- Class-group Bessel averages $B(F, D, \Lambda)$, Böcherer–Schulze-Pillot's representation-number factorization and Böcherer's conjecture (untwisted and class-character twisted) for Yoshida lifts, the general Klein-quadric ($\Lambda^2 \mathbb{Z}^4 \cong \mathbb{Z}^6$) orbital vanishing criterion, and the level-$37$ orbital Böcherer dichotomy (Layer 4).
- Congruent-number elliptic curves $E_n$, Fermat's case $n = 1$, Birch–Stephens conductors, functional equations, and root numbers for all squarefree $n$, Tunnell's unconditional central $L$-value ratios (odd and even $n$), the level-$32$ Yoshida–Böcherer bridge, and Tunnell's congruent-number criterion (Layer 5).

### Not owned here

The following directions lie outside this roadmap and should be treated as motivation for separate future roadmaps rather than as targets to attempt here:

- **Non-lift Böcherer's conjecture and Gan–Gross–Prasad for $\mathrm{SO}(5) \times \mathrm{SO}(2)$.** The proof of Böcherer's conjecture and its refinements for general non-lift Siegel cusp eigenforms on $\mathrm{Sp}_4(\mathbb{Z})$ or paramodular groups $K(N)$ (Dickson–Pitale–Saha–Schmidt 2020; Furusawa–Morimoto 2021, 2024) relies on the refined Gan–Gross–Prasad conjecture for $(\mathrm{SO}(5), \mathrm{SO}(2))$, global theta correspondences for $(\mathrm{GSp}_4, \mathrm{GO}(4,2))$ and $(\mathrm{GSp}_4, \mathrm{GO}(3,2))$, and endoscopic character identities; it belongs to a dedicated future roadmap and is not attempted here.
- **Vector-valued Yoshida lifts of weight $\rho_{k, j}$ ($j > 0$) and Yoshida lifts over totally real fields.** Only scalar-valued degree-$2$ Yoshida lifts over $\mathbb{Q}$ ($k \ge 2$, $j = 0$) are built here.
- **General Pizer type-number formulas and arbitrary non-Eichler orders beyond level $(p^{2r+1}, M)$.** Orders with $p^{2r}$ (even exponent) at a ramified prime, multiple Pizer primes simultaneously with arbitrary conductor patterns beyond §0.2, and general type-number formulas are not targets here (consistent with `QuaternionArithmetic`'s exclusion of general Pizer type-number formulas).
- **Kudla–Millson geometric theta lifts, paramodular newforms, and Saito–Kurokawa / Ikeda / Miyawaki lifts.** Degree-$2$ paramodular forms, Maass/Saito–Kurokawa, Gritsenko, Ikeda, and Miyawaki lifts belong to `SiegelModularForms` Layers 9–10.
- **Full BSD leading-term formulas, finiteness of $\Sha(E_n/\mathbb{Q})$, and Selmer density statistics.** Two-primary Selmer parity belongs to `SelmerIwasawaCohomology` §4.29; Goldfeld-type density theorems for congruent-number twists belong to `CMRankZeroConverse` Layer 5 and `ArithmeticStatisticsPartVII`.

---

## Exact supplier contracts

### From Mathlib

- `QuaternionAlgebra` (`ℍ[R, c₁, c₂, c₃]`), `star`, `Subalgebra`, `Submodule.IsFullLattice`.
- `Matrix`, `Matrix.det`, `Matrix.PosDef`, `Matrix.PosSemidef`, `Matrix.SpecialLinearGroup` (`SL(2, ℤ)`, `SL(4, ℤ)`), `Matrix.symplecticGroup`.
- `UpperHalfPlane`, `ModularForm`, `CuspForm`, `CongruenceSubgroup.Gamma0`, `qExpansion`, `ModularForm.L`, `ModularForm.Λ`.
- `WeierstrassCurve`, `WeierstrassCurve.toAffine.Point`, `WeierstrassCurve.LSeries`, `analyticOrderAt`, `Module.finrank`.
- `LSeries`, `EulerProduct`, `DirichletCharacter`, `Squarefree`, `Int.IsFundamentalDiscr`.

### From Tau Ceti

- `TauCeti.Algebra.Quaternion.NormForm`: `QuaternionAlgebra.normForm`, `QuaternionAlgebra.polar_normForm`, `QuaternionAlgebra.posDef_normForm_of_neg`.
- `TauCeti.RingTheory.IntegralOrder.Basic`, `TauCeti.NumberTheory.Quaternion.Order.Basic`, `TauCeti.NumberTheory.Quaternion.Order.Units`, `TauCeti.NumberTheory.Quaternion.Ramification.Discriminant`: `TauCeti.IntegralOrder.IsOrder`, `TauCeti.QuaternionAlgebra.normOne`, `TauCeti.QuaternionAlgebra.discNat`, and the Hurwitz maximal order `TauCeti.QuaternionAlgebra.hurwitzOrder`.
- `TauCeti.Analysis.Complex.SiegelUpperHalfSpace`, `TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic`: `TauCeti.SiegelUpperHalfSpace`, `TauCeti.siegelAction`, `TauCeti.siegelFactor`, `TauCeti.GLSymplectic`.
- `TauCeti.Algebra.Module.ZLattice.RealModel`, `TauCeti.NumberTheory.ModularForms.ThetaSeries.Basic`: `TauCeti.IntegralLattice.realModel`, `ZLattice.thetaSeries`.
- `TauCeti.NumberTheory.BinaryQuadraticForm.Basic`, `TauCeti.NumberTheory.BinaryQuadraticForm.Reduced`, `TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Class`: `TauCeti.BinaryQuadraticForm`, `TauCeti.IsReducedForm`, `TauCeti.reducedForms`, `TauCeti.BinaryQuadraticForm.picClass`.
- `TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol`, `TauCeti.NumberTheory.FundamentalDiscriminant`: `TauCeti.kroneckerSym`, `TauCeti.kroneckerChar`.
- `TauCeti.NumberTheory.ModularForms.Newforms.Newform`, `TauCeti.NumberTheory.ModularForms.Newforms.Twist`, `TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation`: `HeckeRing.GL2.Newform`, `HeckeRing.GL2.Newform.primitiveTwist`, `CuspForm.frickeCompletedL_functional_equation`.
- `TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass`, `TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic`: `WeierstrassCurve.shortCurve`, `WeierstrassCurve.quadraticTwist`.

### From TauCetiRoadmap.SiegelModularForms

- §§1.1, 1.3, 2.2, 3.1–3.2: holomorphic weights, `SiegelModularForm`, Fourier expansions over half-integral matrices, Siegel's $\Phi$-operator, and cusp forms.
- §§5.1–5.3: degree-$g$ Siegel theta series of even positive-definite lattices, modularity on $\Gamma_0^{(g)}(\ell)$ with character $\chi_L$, and pluriharmonic theta series with automatic cuspidality for $\det^\nu$ ($\nu \ge 1$).
- §§7.3–7.5, 8.1–8.2: congruence-level Hecke operators $T(p), T_1(p^2)$, Satake parameters, degree-$2$ Fourier-coefficient Hecke formula, and spinor $L$-functions.

### From TauCetiRoadmap.QuaternionArithmetic

- §§1.1–1.10, 1.12–1.13: quaternion orders, unit groups, discriminants, codifferent, local maximal/Eichler structure, invertible lattices, and the Hurwitz order.
- §§3.1–3.5, 3.7: invertible right ideals, class sets, connecting ideals, finiteness, and Atkin–Lehner involutions.
- §§5.1–5.2, 5.6, 6.1–6.7: Eichler mass formula, optimal embeddings, local embedding numbers, class-number formula, and worked levels $2, 11, 37$.
- §§7.1–7.7: Brandt matrices, multiplicativity, semisimplicity, trace formula, Jacquet–Langlands interface, worked Brandt matrices, and genus-$1$ theta series of ideals.

### From TauCetiRoadmap.QuaternionicModularForms

- §§2.5, 3.1, 3.5: definite algebraic modular forms $M_E(U, \lambda)$ of weight $\mathrm{Sym}^{2k-4}$, Hecke operators, and stabilizer-weighted Hermitian pairings over $\mathbb{C}$.

### From TauCetiRoadmap.GL2AutomorphicRepresentationsAndTransfer

- §§R17.3.1, R17.3.3, R17.3.9: global Jacquet–Langlands correspondence, split-place Hecke compatibility, and definite quaternionic cuspidal transfer.

### From TauCetiRoadmap.ThetaSeries and TauCetiRoadmap.IntegralLattices

- `ThetaSeries` §§2.1–2.5 and Layer 7: real-lattice model, covolume, level, discriminant character, and Hecke–Schoeneberg modularity.
- `IntegralLattices` Layer B: binary quadratic lattices, quadratic orders, and class groups $\mathrm{Cl}(D)$.

### From TauCetiRoadmap.ModularForms and TauCetiRoadmap.LFunctions

- `ModularForms` §§0.2, 6.1, 7.1–7.2, 9.2, Layer 3, Layer 7: eta quotients, old/new decompositions, partial Atkin–Lehner operators, newform $L$-functions and twists.
- `LFunctions` Layer 0 and Layer 6: completed $L$-function data model and algebraic Hecke Grössencharacters with functional equations and root numbers.

### From TauCetiRoadmap.GrossZagierAndArithmeticHeights

- §§4.7, 5.3–5.5: explicit local toric test-vector constants and the adelic Waldspurger period formula.
- §§6.69, 6.72–6.73, 6.75, 6.77: weight-two holomorphic central-value Rankin–Selberg kernel, endpoint and genus-sum filters, definite period specialization, and central-value square class.

### From TauCetiRoadmap.HalfIntegralWeightModularForms

- §§1.3, 2.2, 3.4, 5.6: Shimura lift, modularity of odd-rank (ternary) theta series, half-integral eta quotients, and Waldspurger's theorem for half-integral weight cusp forms.

### From TauCetiRoadmap.EllipticCurves, TauCetiRoadmap.EllipticCurveModularity, and TauCetiRoadmap.ArithmeticStatisticsPartVI

- `EllipticCurves` Layers 5–6: quadratic twists and Mordell–Weil theorem over $\mathbb{Q}$.
- `EllipticCurveModularity` Layer R29.6: modularity of elliptic curves over $\mathbb{Q}$, entire continuation, and functional equation of $L(E, s)$.
- `ArithmeticStatisticsPartVI` Layer 4: forward Gross–Zagier–Kolyvagin low-analytic-rank theorem ($L(E, 1) \ne 0 \implies \mathrm{rank}_{\mathbb{Z}}\, E(\mathbb{Q}) = 0$).

---

## Provenance

This roadmap specifies the mathematics intrinsically and is intended to be implemented cleanly against Tau Ceti's native carriers rather than by mirroring any external repository. As secondary formalization provenance, several concrete components of Layers 0, 1, 3, 4, and 5 — specifically the explicit level-$32$ Pizer Gram matrices ($G_{32, R_1}, G_{32, R_2}, G_{32, I_{12}}$), the all-genera vanishing and genus-$2$ central-value ratio for $y_{32}$, the general Klein-quadric ($\Lambda^2 \mathbb{Z}^4 \cong \mathbb{Z}^6$) orbital cancellation theorem and level-$37$ dichotomy ($G_{37, C}, G_{37, D}$, $\Phi_{37}$, nine Heegner discriminants, $D = -15, -23$), Fermat's descent and unconditional rank-$0$ BSD for $E_1$, and Tunnell's congruent-number criterion for $n \equiv 3 \pmod 8$ via composite-level Gross heights — have been formalized in Lean 4 (Apache-2.0) in Richard Morley-Smith's repositories [`morley-smith-formal`](https://github.com/rmorleysmith/morley-smith-formal) (DOI [10.5281/zenodo.24966373](https://doi.org/10.5281/zenodo.24966373), entry `tau-track/TauTrack/TunnellBochererBSD`) and [`morley-smith-workshop`](https://github.com/rmorleysmith/morley-smith-workshop) (DOI [10.5281/zenodo.24966434](https://doi.org/10.5281/zenodo.24966434), stages S86–S90). That source work is cited purely as prior art and mathematical verification of the concrete examples; the general theory across arbitrary Eichler and Pizer levels, all scalar weights $k \ge 2$, Hecke equivariance, Böcherer–Schulze-Pillot, Birch–Stephens root numbers, and all odd and even squarefree $n$ in Tunnell's theorem is specified here in full Tau Ceti generality.

---

## References

- A. O. L. Atkin and W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of $W$-operators*, Invent. Math. **48** (1978), 221–243.
- B. J. Birch and N. M. Stephens, *The parity of the rank of the Mordell–Weil group*, Topology **5** (1966), 295–299.
- S. Böcherer, *Bemerkungen über die Dirichletsreihen von Koecher und Maaß*, Mathematica Gottingensis **68** (1986), 1–36.
- S. Böcherer and R. Schulze-Pillot, *Siegel modular forms and theta series attached to quaternion algebras*, Nagoya Math. J. **121** (1991), 35–96.
- S. Böcherer and R. Schulze-Pillot, *Siegel modular forms and theta series attached to quaternion algebras II*, Nagoya Math. J. **147** (1997), 71–106.
- E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften **254**, Springer (1983).
- B. H. Gross, *Heights and the special values of $L$-series*, in *Number Theory (Montreal 1985)*, CMS Conf. Proc. **7**, Amer. Math. Soc. (1987), 115–187.
- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. **84** (1986), 225–320.
- H. Hijikata, A. Pizer, and T. Shemanske, *The basis problem for modular forms on $\Gamma_0(N)$*, Mem. Amer. Math. Soc. **82** (1989), no. 418.
- T. Miyake, *Modular Forms*, Springer (1989).
- R. Morley-Smith, *`morley-smith-formal`: Lean-verified results on modular forms, $L$-functions, explicit formulas, and lattices* (2026), <https://github.com/rmorleysmith/morley-smith-formal>, DOI: 10.5281/zenodo.24966373.
- R. Morley-Smith, *`morley-smith-workshop`: theta series, the Dirichlet algebra and the Siegel tower in Lean 4* (2026), <https://github.com/rmorleysmith/morley-smith-workshop>, DOI: 10.5281/zenodo.24966434.
- A. Pizer, *On the arithmetic of quaternion algebras*, Acta Arith. **31** (1976), 61–89.
- A. Pizer, *An algorithm for computing modular forms on $\Gamma_0(N)$*, J. Algebra **64** (1980), 340–390.
- J. B. Tunnell, *A classical Diophantine problem and modular forms of weight $3/2$*, Invent. Math. **72** (1983), 323–334.
- J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics **288**, Springer (2021).
- J.-L. Waldspurger, *Sur les coefficients de Fourier des formes modulaires de poids demi-entier*, J. Math. Pures Appl. **60** (1981), 375–484.
- H. Yoshida, *Siegel's modular forms and the arithmetic of quadratic forms*, Invent. Math. **60** (1980), 193–248.
- H. Yoshida, *On Siegel modular forms obtained from theta series*, J. Reine Angew. Math. **352** (1984), 184–219.
