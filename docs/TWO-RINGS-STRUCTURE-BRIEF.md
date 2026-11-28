# Brief: the two rings as monoid algebras, and what it means for our Lean

**Date:** 28 November 2026. **Status:** proposed, not agreed. This follows `docs/TWO-RINGS-LINEAR-ALGEBRA.md`. Tags: `[Lean]` = in our tree, `[Mathlib]`, `[open]` = to formalise.

## 1. The structural fact

* **Ring A**, `R⟦X⟧`, is the completed algebra of the additive monoid `(ℕ, +)`. Its truncated matrices are Toeplitz: they do not change under translation `n ↦ n + 1` (`cauchyMatrixHom`, `TwoRings/Matrices.lean`) `[Lean]`.
* **Ring B**, `ArithmeticFunction R`, is the completed algebra of the multiplicative monoid `(ℕ_{>0}, ×)`. Its matrices do not change under dilation `n ↦ dn` (`dirichletMatrixHom`, `vMatrix`) `[Lean]`.
* Unique factorisation gives `(ℕ_{>0}, ×) ≅ ⊕_p (ℕ, +)`. So Ring B is power series in one variable for each prime, `R⟦X₂, X₃, X₅, …⟧`. This explains three things at once:
  * why the two rings differ (one variable against infinitely many; Ring A is Noetherian over a field, `isNoetherianRing_powerSeries`, and Ring B is not);
  * why Ring B is a UFD (Cashwell–Everett);
  * why Euler products exist.
* The projection onto the `p`-th variable is already in our tree. It is the **Bell series** `bellHom : ArithmeticFunction ℂ →+* ℂ⟦X⟧` (`TauTrack/Dedekind/BellHom.lean`) `[Lean]`, with:
  * `bell_moebius`: at each prime, Möbius inversion is `1 − X`;
  * `eq_of_bell_eq`: a multiplicative function is determined by its Bell series at all primes.

## 2. What it says about our objects

* **An eigenform is a multiplicative function.** A Hecke eigenform's coefficient sequence is multiplicative, and its Bell series at `p` is the local factor `1/(1 − a_p X + χ(p)p^{k−1}X²)`. This is the shape our rung results already have:
  * `rungFun_isMultiplicative`, `rungFun_split_pow`, `rungFun_inert_even` and `rungFun_inert_odd` (`S56/RungEuler.lean`, at `i`);
  * `rung4_mul_coprime` (`S56/RungMultiplicative.lean`);
  * `rung_three_pow` (`S56/RungMultiplicativeRho.lean`, at `ρ`, where the ramified prime 3 has local factor `1`).
* **A lattice's theta series lives in Ring A; its Hecke decomposition lands in Ring B.** `dirichletAct` (`TwoRings/Basic.lean`) is the action of Ring B on Ring A through the operators `V_d`. The Brandt systems (`TwoRings/Brandt.lean`) are this bridge for quaternion orders: an `h × h` eigenproblem turns theta series (Ring A) into multiplicative coefficient sequences (Ring B).
* **The type of form shows in the local factors.**
  * CM forms: inert primes have local factor `1/(1 − (±p)ʲX²)` (`rungFun_inert_*`), so half the `a_p` are zero.
  * Non-CM Brandt forms: no such pattern.
  * The zeros of the Gross weight-3/2 forms are a different kind. They come from the root number, not from the local factors. `conjugate_pair_vanishing` is the algebraic form of this. Weight 3/2 is not multiplicative in the same sense (Shimura, Waldspurger).
* **Lower-triangular means recursion.** In Ring A, each coefficient depends on all smaller indices. In Ring B, it depends only on the divisors, and at a prime power only on the two lower powers. This is why Ring B costs `N log N` and Ring A costs `N²`.

## 3. Lean targets `[open]`

1. **`bellHom` over any commutative ring**, not just `ℂ`. Then `TwoRings` (over `ℤ` and `ℚ`) and `Dedekind` share one map.
2. **The product map** `ArithmeticFunction R → ∏_p R⟦X⟧`, given by `f ↦ (bell p f)_p`. Two statements:
   * it is injective on multiplicative functions (this generalises `eq_of_bell_eq`);
   * it sends the convolution of multiplicative functions to the product, coordinate by coordinate.
3. **The multiplicative sieve as a theorem.** Suppose `f` is multiplicative and, at each `p`, satisfies the two-term recursion with parameters `(a_p, c_p)`. Then `bell p f = (1 − a_p X + c_p X²)⁻¹`. The converse holds too. The rung lemmas would then be instances:
   * `rungFun_split_pow` with `c_p = pʲ`;
   * `rungFun_inert_*` with `a_p = 0`.
4. **The Brandt-to-Ring-B bridge.** For a `BrandtSystem` together with an operator family indexed by all `n` that is multiplicative in `n`, the coefficients `n ↦ λ_n(v)` of a common eigenvector `v` form a multiplicative arithmetic function. This needs the `B(n)` for every `n` (the current structure has only `B(2)` and `B(3)`), so it comes after target 1 of the linear-algebra note: deriving the tables from quaternion orders.
5. **A Sturm bound for `Γ₀(N)`.** Search of 28 Nov 2026: `grep -ri sturm` over `TauTrack/` and `TauCeti/NumberTheory/ModularForms/` finds no such bound (`RankinSelberg/SturmZagier.lean` is about periods). Confirm with octo before building it. With the sieve, it turns a finite check at primes into a proof of equality of eigenforms.

## 4. The numerical-testing trick

To test an identity between eigenforms, or to extract one from a lattice or a quaternion order:

1. **Do the expensive step only at primes.** Here that means lattice enumeration, quaternion ideal counts or `B(p)`. For CM levels, get `a_p` from a norm representation `p = N(π)` (Cornacchia), with no enumeration, and set `a_p = 0` at inert primes.
2. **Fill in every `n ≤ X` with a linear sieve.** At prime powers, use `a_{p^{e+1}} = a_p a_{p^e} − χ(p)p^{k−1}a_{p^{e−1}}`. For coprime `m, n`, use `a_{mn} = a_m a_n`. This takes `O(X)` operations after about `X / log X` prime computations.
3. **Prefer Dirichlet-side (divisor-matrix) operations, which cost `N log N`.** Use an FFT, or avoid them, for Cauchy products, which cost `N²`.
4. **Stop at the Sturm bound** `(k/12)·N·∏_{p|N}(1 + 1/p)`. Agreement up to it is a proof, not just evidence.
5. **Keep it exact.** Use integer characteristic polynomials, and work in `ℚ(√d)` for the irrational eigenvalues, instead of float eigenvalues.

Applied to `scripts/numerics/two_rings_linear_algebra.py`: Part 3 can drop the quaternary theta enumeration and rebuild every `a_n` from the Brandt eigenvector at primes. The `brandt*` eigenvalue checks in Lean then need only the prime values.

Credits: Bell series (E. T. Bell), Cashwell–Everett on the Dirichlet ring, Hecke's Euler products, Sturm's bound. No novelty is claimed.
