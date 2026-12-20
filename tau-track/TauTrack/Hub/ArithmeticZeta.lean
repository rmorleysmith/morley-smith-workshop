module

public import TauTrack.S73.LambdaWitt
public import TauTrack.CauchyDirichlet.CMLadder
public import TauTrack.S62.LagrangianPoints
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.BellSeries
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
public import TauCeti.NumberTheory.NumberField.PrimeIdeal
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.RingTheory.PowerSeries.Log
import all Mathlib.Algebra.Algebra.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.RingTheory.PowerSeries.Log
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.RingTheory.WittVector.Big.Basic
import all TauTrack.CauchyDirichlet.Witt
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.Colimit.DirectLimit
import TauCeti.FieldTheory.Minpoly
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Invariant.Basic
import TauCeti.RingTheory.Norm.Congruence
import TauCeti.RingTheory.Norm.Divisibility
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.TensorProduct.Free
import TauCeti.RingTheory.Unramified.AlgEquiv

/-!
# Hub: the arithmetic zeta function from point counts

For a scheme `X` of finite type over `ℤ`, the zeta function is the Euler product over the primes
of the local zetas `Z(X_p, T) = exp(Σ_{n ≥ 1} Nₙ(X_p) Tⁿ/n)`, where `Nₙ(X_p) = #X(𝔽_{pⁿ})`, read
at `T = p^{−s}`. In the language of the corpus a local zeta is a big Witt vector: if the ghost
components of `x_p ∈ W(R)` are the point counts, `w_n(x_p) = Nₙ(X_p)`, then
`θ log Z = Σ Nₙ Tⁿ = ghost(x_p)`, and by the ghost identity (`theta_wittSeries`)
`Z = E(x_p)⁻¹ = E(−x_p)`. So an arithmetic zeta function is a family of Witt vectors, one per
prime, sent through the Bell map's inverse (`CauchyDirichlet/Bell.lean`, `multiplicativeEquiv`).

## The general object

* `arithmeticZeta x`: the multiplicative arithmetic function with Bell series `E(−x_p)` at `p`;
  `bell_arithmeticZeta_mul`: `bell_p(ζ_x) · E(x_p) = 1`.
* `arithmeticZeta_add`, `arithmeticZeta_zero`, `arithmeticZeta_sum`: **disjoint unions go to
  Dirichlet products** (Witt addition is the product of local factors, `wittSeries_add`);
  `arithmeticZetaHom` is the resulting monoid map, injective (`arithmeticZeta_injective`).
* `eq_arithmeticZeta`: a multiplicative function whose Bell series inverts `E(x_p)` at every `p`
  is `ζ_x`.
* `logDeriv_arithmeticZeta_apply`: **the point counts are the logarithmic derivative**,
  `(ζ_x⁻¹ ⋆ D_{v_p} ζ_x)(pⁿ) = w_n(x_p)`; with `D_log = Σ_p log p · D_{v_p}` this is
  `−ζ_X'/ζ_X(s) = Σ_p Σ_n Nₙ(X_p) log p · p^{−ns}`.
* `logOf_wittSeries_neg`: over a `ℚ`-algebra, `log E(−x) = Σ w_n(x) Tⁿ/n`, so `E(−x_p)` is
  `exp(Σ Nₙ Tⁿ/n)` in TauCeti's `logOf` language.

## Instances

Each line: the scheme, its Witt vector at `p`, its zeta function, its point counts.

* `Spec ℤ`: `[1]`; Riemann's `ζ` (`arithmeticZeta_spec_int`); one point.
* `𝔸ʲ`: `[pʲ]`; `n ↦ nʲ`, that is `ζ(s − j)` (`arithmeticZeta_affine`); `p^{jn}` points.
* `ℙⁿ`: `Σ_{j ≤ n} [pʲ]`; `∏_{j ≤ n} ζ(s − j)` (`arithmeticZeta_projective`); `#ℙⁿ(𝔽_{pᵐ})` by
  Mathlib's count, for every `m ≥ 1` (`logDeriv_arithmeticZeta_projective`).
* `LG(N, 2N)`: `Σ_{S ⊆ [N]} [p^{ΣS}]`; `∏_S ζ(s − ΣS)` (`arithmeticZeta_lagrangian`);
  `#LG(𝔽_p)` at `m = 1` (`ghost_lagrangian_one`, from `natCard_lagrangianSub_eq_sum`).
* `Spec 𝓞_K`: `Σ_{𝔭 ∣ p} V_{f_𝔭}[1]`; the ideal counts of `ζ_K`, TauCeti's `normCoeff K 1`
  (`arithmeticZeta_numberField`); `Σ_{f_𝔭 ∣ m} f_𝔭` (`ghost_numberField`).

Elliptic curves over `ℚ` are in `Hub/HasseWeilZeta.lean`.

The Witt reading of the zeta function is classical: the local zeta as an element of `W(ℤ)` with
ghost components the point counts (Grothendieck, Cartier; see Ramachandran, *Zeta functions,
Grothendieck groups, and the Witt ring*, Bull. Sci. Math. 2015), Dwork's rationality, Weil's
point counts of Grassmannians. What the file adds is the link to the corpus: the same Bell map
that carries Hecke's Euler products carries the point counts. S75, task T1
(`docs/ZETA-TATE-CONSOLIDATION.md`). DeepMind's PaperLib has a local zeta of a scheme over a finite
field (`Scheme.Hom.hasseWeilZeta`); it is not imported here.
-/

@[expose] public section

open PowerSeries ArithmeticFunction TauCeti TauCeti.BigWitt TauTrack TauTrack.CauchyDirichlet
open scoped ArithmeticFunction.zeta LinearAlgebra.Projectivization

namespace TauTrack.Hub

section General

variable {R : Type*} [CommRing R]

/-! ### Witt sums -/

theorem wittSeries_neg_mul (x : BigWittVector ⊤ R) :
    wittSeries (-x).coeff * wittSeries x.coeff = 1 := by
  rw [← wittSeries_add, neg_add_cancel, wittSeries_zero]

/-- `E(Σ xᵢ) = ∏ E(xᵢ)`. -/
theorem wittSeries_finsetSum {ι : Type*} (s : Finset ι) (f : ι → BigWittVector ⊤ R) :
    wittSeries (∑ i ∈ s, f i).coeff = ∏ i ∈ s, wittSeries (f i).coeff := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittSeries_zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, wittSeries_add, ih]

theorem ghostSeries_zero : ghostSeries (0 : BigWittVector ⊤ R).coeff = 0 := by
  have h := ghostSeries_add (0 : BigWittVector ⊤ R) 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem ghostSeries_neg (x : BigWittVector ⊤ R) :
    ghostSeries (-x).coeff = -ghostSeries x.coeff := by
  have h := ghostSeries_add x (-x)
  rw [add_neg_cancel, ghostSeries_zero] at h
  linear_combination -h

theorem ghostSeries_finsetSum {ι : Type*} (s : Finset ι) (f : ι → BigWittVector ⊤ R) :
    ghostSeries (∑ i ∈ s, f i).coeff = ∑ i ∈ s, ghostSeries (f i).coeff := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ghostSeries_zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ghostSeries_add, ih]

theorem coeff_ghostSeries_teichmuller (a : R) {n : ℕ} (hn : n ≠ 0) :
    coeff n (ghostSeries (teichmuller a).coeff) = a ^ n := by
  rw [ghostSeries, coeff_mk, ite_eq_right hn, ghostPolynomial_teichmuller a hn]

/-! ### The arithmetic zeta function of a family of local Witt vectors -/

/-- **The arithmetic zeta function** of a family of Witt vectors `x_p`, one for each prime: the
multiplicative arithmetic function whose Bell series at `p` is `E(−x_p) = E(x_p)⁻¹`. When the
ghost components of `x_p` are the point counts `#X(𝔽_{pⁿ})`, this is `ζ_X`. -/
noncomputable def arithmeticZeta (x : Nat.Primes → BigWittVector ⊤ R) : ArithmeticFunction R :=
  eulerProduct fun q : Nat.Primes ↦ ofPowerSeries q (wittSeries (-(x q)).coeff)

theorem arithmeticZeta_isMultiplicative (x : Nat.Primes → BigWittVector ⊤ R) :
    (arithmeticZeta x).IsMultiplicative :=
  isMultiplicative_eulerProduct_ofPowerSeries _ fun _ ↦ constantCoeff_wittSeries _

theorem bell_arithmeticZeta (x : Nat.Primes → BigWittVector ⊤ R) {p : ℕ} (hp : p.Prime) :
    bell p (arithmeticZeta x) = wittSeries (-(x ⟨p, hp⟩)).coeff :=
  bell_eulerProduct (fun q ↦ wittSeries (-(x q)).coeff) (fun _ ↦ constantCoeff_wittSeries _)
    ⟨p, hp⟩

/-- **The local zeta inverts `E(x_p)`.** -/
theorem bell_arithmeticZeta_mul (x : Nat.Primes → BigWittVector ⊤ R) {p : ℕ} (hp : p.Prime) :
    bell p (arithmeticZeta x) * wittSeries (x ⟨p, hp⟩).coeff = 1 := by
  rw [bell_arithmeticZeta x hp, wittSeries_neg_mul]

/-- A multiplicative function whose local factors invert `E(x_p)` is `ζ_x`. -/
theorem eq_arithmeticZeta {f : ArithmeticFunction R} (hf : f.IsMultiplicative)
    (x : Nat.Primes → BigWittVector ⊤ R)
    (h : ∀ (p : ℕ) (hp : p.Prime), bell p f * wittSeries (x ⟨p, hp⟩).coeff = 1) :
    f = arithmeticZeta x :=
  eq_of_bell_eq hf (arithmeticZeta_isMultiplicative x) fun p hp ↦
    left_inv_eq_right_inv (h p hp) (by rw [mul_comm]; exact bell_arithmeticZeta_mul x hp)

/-- **The empty scheme**: `ζ_0 = 1`. -/
theorem arithmeticZeta_zero : arithmeticZeta (0 : Nat.Primes → BigWittVector ⊤ R) = 1 :=
  (eq_arithmeticZeta isMultiplicative_one 0 fun p hp ↦ by
    rw [bell_one hp.one_lt, one_mul]
    exact wittSeries_zero).symm

/-- **Disjoint unions go to Dirichlet products**: `ζ_{x + y} = ζ_x ⋆ ζ_y`. -/
theorem arithmeticZeta_add (x y : Nat.Primes → BigWittVector ⊤ R) :
    arithmeticZeta (x + y) = arithmeticZeta x * arithmeticZeta y :=
  (eq_arithmeticZeta ((arithmeticZeta_isMultiplicative x).mul
    (arithmeticZeta_isMultiplicative y)) (x + y) fun p hp ↦ by
    have hxy : (x + y) ⟨p, hp⟩ = x ⟨p, hp⟩ + y ⟨p, hp⟩ := rfl
    rw [bell_mul hp, hxy, wittSeries_add]
    calc _ = (bell p (arithmeticZeta x) * wittSeries (x ⟨p, hp⟩).coeff) *
          (bell p (arithmeticZeta y) * wittSeries (y ⟨p, hp⟩).coeff) := by ring
      _ = 1 := by rw [bell_arithmeticZeta_mul, bell_arithmeticZeta_mul, one_mul]).symm

theorem arithmeticZeta_neg_mul (x : Nat.Primes → BigWittVector ⊤ R) :
    arithmeticZeta (-x) * arithmeticZeta x = 1 := by
  rw [← arithmeticZeta_add, neg_add_cancel, arithmeticZeta_zero]

theorem arithmeticZeta_sum {ι : Type*} (s : Finset ι) (x : ι → Nat.Primes → BigWittVector ⊤ R) :
    arithmeticZeta (fun p ↦ ∑ i ∈ s, x i p) = ∏ i ∈ s, arithmeticZeta (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact arithmeticZeta_zero
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← ih, ← arithmeticZeta_add]
    congr 1
    funext p
    rw [Finset.sum_insert ha, Pi.add_apply]

/-- `ζ` as a monoid map from (families of local Witt vectors, `+`) to (`ArithmeticFunction R`,
`⋆`). -/
noncomputable def arithmeticZetaHom :
    Multiplicative (Nat.Primes → BigWittVector ⊤ R) →* ArithmeticFunction R where
  toFun x := arithmeticZeta x.toAdd
  map_one' := arithmeticZeta_zero
  map_mul' x y := arithmeticZeta_add x.toAdd y.toAdd

/-- **The zeta function determines the local Witt vectors.** -/
theorem arithmeticZeta_injective :
    Function.Injective (arithmeticZeta : (Nat.Primes → BigWittVector ⊤ R) → _) := by
  intro x y h
  funext p
  have hb := congrArg (bell p) h
  rw [bell_arithmeticZeta x p.prop, bell_arithmeticZeta y p.prop] at hb
  exact neg_injective (wittSeries_injective hb)

/-! ### Point counts are the logarithmic derivative -/

/-- **The Bell series of `ζ_x⁻¹ ⋆ D_{v_p} ζ_x` is the ghost series of `x_p`.** -/
theorem bell_logDeriv_arithmeticZeta (x : Nat.Primes → BigWittVector ⊤ R) {p : ℕ}
    (hp : p.Prime) :
    bell p (arithmeticZeta (-x) * valDerivation p (arithmeticZeta x)) =
      ghostSeries (x ⟨p, hp⟩).coeff :=
  S73.LambdaWitt.bell_logDeriv_witt hp _ (bell_arithmeticZeta_mul x hp) (arithmeticZeta_neg_mul x)

/-- **The point counts**: `(ζ_x⁻¹ ⋆ D_{v_p} ζ_x)(pⁿ) = w_n(x_p)` for `n ≥ 1`. -/
theorem logDeriv_arithmeticZeta_apply (x : Nat.Primes → BigWittVector ⊤ R) {p : ℕ}
    (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) :
    (arithmeticZeta (-x) * valDerivation p (arithmeticZeta x)) (p ^ n) =
      ghostPolynomial n (x ⟨p, hp⟩).coeff := by
  have h := congrArg (coeff n) (bell_logDeriv_arithmeticZeta x hp)
  rwa [coeff_bell, ghostSeries, coeff_mk, ite_eq_right hn] at h

end General

section Log

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- **`E(−x) = exp(Σ w_n(x) Tⁿ/n)`** over a `ℚ`-algebra: the local zeta with point counts
`w_n(x)`, in TauCeti's `logOf` language. -/
theorem logOf_wittSeries_neg (x : BigWittVector ⊤ A) :
    logOf (wittSeries (-x).coeff) =
      PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • coeff n (ghostSeries x.coeff) := by
  rw [logOf_eq_mk_iff (constantCoeff_wittSeries _)]
  refine X_mul_cancel ?_
  have hθ := theta_wittSeries (-x).coeff
  rw [ghostSeries_neg, S73.LambdaWitt.theta_eq_thetaX, thetaX] at hθ
  have hsh : ghostSeries x.coeff =
      X * PowerSeries.mk fun n ↦ coeff (n + 1) (ghostSeries x.coeff) := by
    ext n
    rcases n with _ | n
    · simp [ghostSeries]
    · rw [coeff_succ_X_mul, coeff_mk]
  rw [← mul_assoc, ← hsh, hθ]
  ring

end Log

/-! ## Instances -/

section Instances

variable {R : Type*} [CommRing R]

theorem natCast_pow_apply_prime_pow (j : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((pow j : ArithmeticFunction ℕ) : ArithmeticFunction R) (p ^ e) = ((p : R) ^ j) ^ e := by
  rw [natCoe_apply, pow_apply, ite_eq_right (fun h ↦ pow_ne_zero e hp.ne_zero h.2)]
  push_cast
  ring

/-- **Affine space `𝔸ʲ`**: the Witt vector `[pʲ]` at each `p` gives `n ↦ nʲ`, that is
`ζ(s − j)`. -/
theorem arithmeticZeta_affine (j : ℕ) :
    arithmeticZeta (fun p : Nat.Primes ↦ teichmuller ((p : R) ^ j)) =
      ((pow j : ArithmeticFunction ℕ) : ArithmeticFunction R) := by
  refine (eq_arithmeticZeta isMultiplicative_pow.natCast _ fun p hp ↦ ?_).symm
  rw [wittSeries_teichmuller]
  have hp1 : ((pow j : ArithmeticFunction ℕ) : ArithmeticFunction R) p = (p : R) ^ j := by
    simpa using natCast_pow_apply_prime_pow (R := R) j hp 1
  have h := bell_mul_heckePoly_of_isMultiplicative (p := p) (c := (0 : R))
    (f := ((pow j : ArithmeticFunction ℕ) : ArithmeticFunction R)) isMultiplicative_pow.natCast
    fun e ↦ by
      rw [hp1, natCast_pow_apply_prime_pow j hp, natCast_pow_apply_prime_pow j hp,
        natCast_pow_apply_prime_pow j hp]
      ring
  rw [hp1] at h
  simpa [heckePoly] using h

/-- **`Spec ℤ`**: the Witt vector `[1]` at each `p` gives Riemann's `ζ`. -/
theorem arithmeticZeta_spec_int :
    arithmeticZeta (fun _ : Nat.Primes ↦ teichmuller (1 : R)) =
      ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction R) := by
  simpa [pow_zero_eq_zeta] using arithmeticZeta_affine (R := R) 0

/-- **Projective space `ℙⁿ`**: `ζ_{ℙⁿ} = ∏_{j ≤ n} ζ(s − j)`. -/
theorem arithmeticZeta_projective (n : ℕ) :
    arithmeticZeta (fun p : Nat.Primes ↦ ∑ j ∈ Finset.range (n + 1), teichmuller ((p : R) ^ j)) =
      ∏ j ∈ Finset.range (n + 1), ((pow j : ArithmeticFunction ℕ) : ArithmeticFunction R) := by
  rw [arithmeticZeta_sum (Finset.range (n + 1)) fun j p ↦ teichmuller ((p : R) ^ j)]
  exact Finset.prod_congr rfl fun j _ ↦ arithmeticZeta_affine j

/-- The ghost components of `Σ_{j ≤ n} [aʲ]`: `Σ_{j ≤ n} (aᵐ)ʲ`. -/
theorem ghost_projective (n : ℕ) (a : R) {m : ℕ} (hm : m ≠ 0) :
    ghostPolynomial m (∑ j ∈ Finset.range (n + 1), teichmuller (a ^ j)).coeff =
      ∑ j ∈ Finset.range (n + 1), (a ^ m) ^ j := by
  have h := congrArg (coeff m) (ghostSeries_finsetSum (Finset.range (n + 1))
    fun j ↦ teichmuller (a ^ j))
  rw [ghostSeries, coeff_mk, ite_eq_right hm, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_ghostSeries_teichmuller _ hm, ← pow_mul, ← pow_mul, mul_comm]

/-- `#ℙⁿ(𝔽_{pᵐ}) = Σ_{j ≤ n} (pᵐ)ʲ`, from Mathlib's count. -/
theorem card_projective_galoisField (n p : ℕ) [Fact p.Prime] {m : ℕ} (hm : m ≠ 0) :
    Nat.card (ℙ (GaloisField p m) (Fin (n + 1) → GaloisField p m)) =
      ∑ j ∈ Finset.range (n + 1), (p ^ m) ^ j := by
  have hr : Module.finrank (GaloisField p m) (Fin (n + 1) → GaloisField p m) = n + 1 :=
    Module.finrank_fin_fun _
  rw [Projectivization.card_of_finrank _ _ hr, GaloisField.card p m hm]

/-- **The point counts of `ℙⁿ`**: `(ζ_{ℙⁿ}⁻¹ ⋆ D_{v_p} ζ_{ℙⁿ})(pᵐ) = #ℙⁿ(𝔽_{pᵐ})`, with Mathlib's
count of the points of a projective space over a finite field. -/
theorem logDeriv_arithmeticZeta_projective (n : ℕ) {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    (hm : m ≠ 0) :
    (arithmeticZeta (-fun q : Nat.Primes ↦ ∑ j ∈ Finset.range (n + 1), teichmuller ((q : R) ^ j)) *
        valDerivation p (arithmeticZeta
          fun q : Nat.Primes ↦ ∑ j ∈ Finset.range (n + 1), teichmuller ((q : R) ^ j))) (p ^ m) =
      (Nat.card (ℙ (GaloisField p m) (Fin (n + 1) → GaloisField p m)) : R) := by
  rw [logDeriv_arithmeticZeta_apply _ hp.out hm]
  change ghostPolynomial m (∑ j ∈ Finset.range (n + 1), teichmuller ((p : R) ^ j)).coeff = _
  rw [ghost_projective n (p : R) hm, card_projective_galoisField n p hm]
  push_cast
  rfl

/-- **The Lagrangian Grassmannian `LG(N, 2N)`**: `ζ_{LG} = ∏_{S ⊆ [N]} ζ(s − ΣS)`. -/
theorem arithmeticZeta_lagrangian (N : ℕ) :
    arithmeticZeta (fun p : Nat.Primes ↦ ∑ S ∈ (Finset.range N).powerset,
        teichmuller ((p : R) ^ (∑ k ∈ S, (k + 1)))) =
      ∏ S ∈ (Finset.range N).powerset,
        ((pow (∑ k ∈ S, (k + 1)) : ArithmeticFunction ℕ) : ArithmeticFunction R) := by
  rw [arithmeticZeta_sum _ fun S p ↦ teichmuller ((p : R) ^ (∑ k ∈ S, (k + 1)))]
  exact Finset.prod_congr rfl fun S _ ↦ arithmeticZeta_affine _

/-- **`#LG(N, 2N)(𝔽_p)`** is the first ghost component: the point count over `𝔽_p` read off
the zeta function (`natCard_lagrangianSub_eq_sum`). -/
theorem ghost_lagrangian_one (N p : ℕ) [Fact p.Prime] :
    ghostPolynomial 1 (∑ S ∈ (Finset.range N).powerset,
        teichmuller ((p : R) ^ (∑ k ∈ S, (k + 1)))).coeff =
      (Nat.card (Siegel.LagrangianSub p N) : R) := by
  have h := congrArg (coeff 1) (ghostSeries_finsetSum (Finset.range N).powerset
    fun S ↦ teichmuller ((p : R) ^ (∑ k ∈ S, (k + 1))))
  rw [ghostSeries, coeff_mk, ite_eq_right one_ne_zero, map_sum] at h
  rw [h, Siegel.natCard_lagrangianSub_eq_sum]
  push_cast
  exact Finset.sum_congr rfl fun S _ ↦ by rw [coeff_ghostSeries_teichmuller _ one_ne_zero, pow_one]

end Instances

section NumberField

open Ideal IsDedekindDomain NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The local Witt vector of `Spec 𝓞_K` at `p`: `Σ_{𝔭 ∣ p} V_{f_𝔭}[1]`, one closed point of
degree `f_𝔭` for each prime above `p`. -/
noncomputable def numberFieldWitt (p : ℕ) : BigWittVector ⊤ ℂ :=
  ∑ 𝔭 ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K), versch (𝔭.inertiaDeg ℤ) (teichmuller 1)

theorem inertiaDeg_ne_zero_of_mem {p : ℕ} (hp : p.Prime) {𝔭 : Ideal (𝓞 K)}
    (h𝔭 : 𝔭 ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K)) : 𝔭.inertiaDeg ℤ ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : 𝔭.IsPrime := (TauCeti.NumberField.mem_primesOverFinset_span_natCast_iff.mp h𝔭).1
  exact (inertiaDeg_pos 𝔭 ℤ).ne'

theorem wittSeries_numberFieldWitt {p : ℕ} (hp : p.Prime) :
    wittSeries (numberFieldWitt K p).coeff =
      ∏ 𝔭 ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K), (1 - X ^ 𝔭.inertiaDeg ℤ) := by
  rw [numberFieldWitt, wittSeries_finsetSum]
  refine Finset.prod_congr rfl fun 𝔭 h𝔭 ↦ ?_
  rw [wittSeries_versch_teichmuller (inertiaDeg_ne_zero_of_mem K hp h𝔭), map_one, one_mul]

/-- **`Spec 𝓞_K`**: the arithmetic zeta of the Witt vectors `Σ_{𝔭 ∣ p} V_{f_𝔭}[1]` is Dedekind's
`ζ_K`, TauCeti's ideal-counting coefficients `normCoeff K 1`. -/
theorem arithmeticZeta_numberField :
    arithmeticZeta (fun q : Nat.Primes ↦ numberFieldWitt K q) = normCoeff K 1 := by
  refine (eq_arithmeticZeta (IdealArithmeticFunction.isMultiplicative_one (K := K)).normCoeff _
    fun p hp ↦ ?_).symm
  change bell p (normCoeff K 1) * wittSeries (numberFieldWitt K p).coeff = 1
  rw [wittSeries_numberFieldWitt K hp]
  have h := IdealArithmeticFunction.bellSeries_normCoeff_one_mul_prod_one_sub_X_pow K hp
  convert h using 2
  ext k
  rw [coeff_bell, ArithmeticFunction.coeff_bellSeries]

/-- For `n ≥ 1`, `ζ_{𝓞_K}(n)` counts the ideals of `𝓞_K` of norm `n`. -/
theorem arithmeticZeta_numberField_apply {n : ℕ} (hn : n ≠ 0) :
    arithmeticZeta (fun q : Nat.Primes ↦ numberFieldWitt K q) n = (dedekindZetaCoeff K n : ℂ) := by
  rw [arithmeticZeta_numberField, normCoeff_one_apply, ite_eq_right hn]

/-- **The ghost components of `Spec 𝓞_K` at `p`**: `w_m = Σ_{𝔭 ∣ p, f_𝔭 ∣ m} f_𝔭`, the number
of `𝔽_{pᵐ}`-points of `Spec(𝓞_K/p)_red`. -/
theorem ghost_numberField {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : m ≠ 0) :
    ghostPolynomial m (numberFieldWitt K p).coeff =
      ∑ 𝔭 ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K),
        if 𝔭.inertiaDeg ℤ ∣ m then (𝔭.inertiaDeg ℤ : ℂ) else 0 := by
  have h := congrArg (coeff m) (ghostSeries_finsetSum
    (primesOverFinset (span {(p : ℤ)}) (𝓞 K))
    fun 𝔭 ↦ versch (𝔭.inertiaDeg ℤ) (teichmuller (1 : ℂ)))
  rw [ghostSeries, coeff_mk, ite_eq_right hm, map_sum] at h
  rw [numberFieldWitt, h]
  refine Finset.sum_congr rfl fun 𝔭 h𝔭 ↦ ?_
  rw [ghostSeries, coeff_mk, ite_eq_right hm, ghostPolynomial_versch_teichmuller
    (inertiaDeg_ne_zero_of_mem K hp h𝔭) _ hm]
  simp

end NumberField

end TauTrack.Hub
