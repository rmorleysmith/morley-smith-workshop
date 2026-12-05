import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.Algebra.TotalMonoidAlgebra.Defs
import TauTrack.CauchyDirichlet.Bell

/-!
# The Cauchy and Dirichlet algebras as convolution algebras of coalgebras

S73 (`docs/S73-PLAN.md` §8.6), round 4, stage 3: the corpus's two clocks are the duals of one
construction, a coalgebra.

* **The decomposition coalgebra** `DecompCoalg M R` of a monoid `M` in which every element has
  finitely many factorisations (`Finset.HasMulAntidiagonal M`): the free module on `M` with
  `Δ e_m = ∑_{ab = m} e_a ⊗ e_b` and `ε e_m = [m = 1]`. It is a coalgebra over any commutative
  semiring (`instCoalgebra`): coassociativity is the associativity of `M`, and the counit
  axioms are `1 · m = m = m · 1`.
* **Its convolution algebra is the total algebra of `M`** (`convEquiv`): for an `R`-algebra `A`,
  Mathlib's convolution product on `R`-linear maps `DecompCoalg M R → A` is the convolution
  product on all functions `M → A`, `TotalMonoidAlgebra A M`.
* **The two clocks.**
  - Additive clock, `M = Multiplicative ℕ`: the **Cauchy coalgebra**
    `Δ e_n = ∑_{a + b = n} e_a ⊗ e_b`, and `cauchyEquiv` identifies its convolution algebra
    with the power series `A⟦X⟧` under the Cauchy product.
  - Multiplicative clock, `M = ℕ+`: the **divisor coalgebra** `Δ e_n = ∑_{de = n} e_d ⊗ e_e`,
    and `dirichletEquiv` identifies its convolution algebra with the arithmetic functions under
    Dirichlet convolution. For this, `ℕ+` gets the instance `HasMulAntidiagonal ℕ+`, listed as a
    TODO in Mathlib's `Mathlib/Algebra/Order/Antidiag/Prod.lean`.
* **Factor-closed submonoids give coalgebra maps** (`mapCoalgHom`): an injective monoid map
  `φ : M →* N` whose image contains every factor of its elements maps `Δ` to `Δ`. Dually,
  restriction along `φ` is an algebra map of convolution algebras (Mathlib's
  `CoalgHom.convPrecomp`).
* **The Bell map is dual to the powers of `p`** (`bell_eq_cauchyEquiv_convPrecomp`): the
  powers of a prime are factor-closed in `ℕ+`, by unique factorisation, and the dual of
  `k ↦ p^k` is the Bell series `f ↦ ∑ f(p^k) X^k` of `TauTrack/CauchyDirichlet/Bell.lean`. That
  the Bell map is a ring homomorphism is the statement that `{p^k}` is factor-closed.

Credits: coalgebras of monoids with finite decomposition (Cartier, and the "Dirichlet
coalgebra" of Joni–Rota, *Coalgebras and bialgebras in combinatorics*, 1979, from memory);
the convolution algebra is Mathlib's (Dillies–Mrugała–Xie, `RingTheory/Coalgebra/Convolution`),
the total monoid algebra is Mathlib's (Xia–Dillies, `Algebra/TotalMonoidAlgebra/Defs`), and the
`ℕ+` antidiagonal copies Mellendijk's construction in `Mathlib/Algebra/Order/Antidiag/Nat.lean`.
-/

namespace TauTrack.S73.DirichletCoalgebra

open Finset TensorProduct Coalgebra WithConv

noncomputable section

/-! ## Divisors in `ℕ+` -/

set_option backward.isDefEq.respectTransparency false in
/-- The pairs `(d, e)` of positive integers with `d * e = n`. This fills the TODO
"For `PNat`, `HasMulAntidiagonal` will recover the set of divisors" of Mathlib's
`Mathlib/Algebra/Order/Antidiag/Prod.lean`, by Mellendijk's construction for `Additive ℕ+`. -/
instance instHasMulAntidiagonalPNat : HasMulAntidiagonal ℕ+ where
  mulAntidiagonal n := (Nat.divisorsAntidiagonal n).attach.map
    ⟨fun x =>
      (⟨x.val.1, Nat.pos_of_mem_divisors <| Nat.fst_mem_divisors_of_mem_antidiagonal x.prop⟩,
        ⟨x.val.2, Nat.pos_of_mem_divisors <| Nat.snd_mem_divisors_of_mem_antidiagonal x.prop⟩),
      fun _ _ h => Subtype.ext <| Prod.ext (congr_arg (·.1.val) h) (congr_arg (·.2.val) h)⟩
  mem_mulAntidiagonal {n x} := by
    simp_rw [Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk, Prod.ext_iff,
      true_and, ← PNat.coe_inj, Subtype.exists]
    simp

/-- Sums over the divisor pairs of `n : ℕ+` are sums over `Nat.divisorsAntidiagonal n`. -/
theorem sum_mulAntidiagonal_pnat {A : Type*} [AddCommMonoid A] (n : ℕ+) (F : ℕ → ℕ → A) :
    ∑ p ∈ mulAntidiagonal n, F p.1 p.2 = ∑ x ∈ (n : ℕ).divisorsAntidiagonal, F x.1 x.2 := by
  refine sum_nbij' (fun p => ((p.1 : ℕ), (p.2 : ℕ))) (fun x => (x.1.toPNat', x.2.toPNat'))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_mulAntidiagonal] at hp
    subst hp
    simp [Nat.mem_divisorsAntidiagonal]
  · intro x hx
    simp only [Nat.mem_divisorsAntidiagonal] at hx
    obtain ⟨hx, hn⟩ := hx
    have h1 : 0 < x.1 := Nat.pos_of_ne_zero fun h => hn (by simp [← hx, h])
    have h2 : 0 < x.2 := Nat.pos_of_ne_zero fun h => hn (by simp [← hx, h])
    simp only [mem_mulAntidiagonal, ← PNat.coe_inj, PNat.mul_coe,
      PNat.toPNat'_coe h1, PNat.toPNat'_coe h2, hx]
  · intro p _
    simp [PNat.coe_toPNat']
  · intro x hx
    simp only [Nat.mem_divisorsAntidiagonal] at hx
    obtain ⟨hx, hn⟩ := hx
    have h1 : 0 < x.1 := Nat.pos_of_ne_zero fun h => hn (by simp [← hx, h])
    have h2 : 0 < x.2 := Nat.pos_of_ne_zero fun h => hn (by simp [← hx, h])
    simp [PNat.toPNat'_coe h1, PNat.toPNat'_coe h2]
  · intro p _
    rfl

/-! ## The decomposition coalgebra -/

/-- The **decomposition coalgebra** of `M` over `R`: the free `R`-module on `M`, a type synonym
for `M →₀ R` (which carries Mathlib's grouplike coalgebra instead), with
`Δ e_m = ∑_{ab = m} e_a ⊗ e_b` and `ε e_m = [m = 1]`. -/
def DecompCoalg (M R : Type*) [CommSemiring R] : Type _ := M →₀ R

namespace DecompCoalg

variable {M R : Type*} [CommSemiring R]

instance : AddCommMonoid (DecompCoalg M R) := inferInstanceAs (AddCommMonoid (M →₀ R))

instance : Module R (DecompCoalg M R) := inferInstanceAs (Module R (M →₀ R))

/-- The basis vector `e m`. -/
def e (m : M) : DecompCoalg M R := (Finsupp.single m 1 : M →₀ R)

variable {N : Type*} [AddCommMonoid N] [Module R N]

/-- The linear map out of `DecompCoalg M R` with values `v m` on the basis. -/
def lift (v : M → N) : DecompCoalg M R →ₗ[R] N := Finsupp.linearCombination R v

@[simp]
theorem lift_e (v : M → N) (m : M) : lift (R := R) v (e m) = v m :=
  (Finsupp.linearCombination_single R 1 m).trans (one_smul R (v m))

/-- Linear maps out of `DecompCoalg M R` agree when they agree on the basis. -/
theorem hom_ext {f g : DecompCoalg M R →ₗ[R] N} (h : ∀ m, f (e m) = g (e m)) : f = g :=
  Finsupp.lhom_ext' fun m => LinearMap.ext_ring (h m)

variable [DecidableEq M]

instance instCoalgebraStruct [Mul M] [One M] [HasMulAntidiagonal M] :
    CoalgebraStruct R (DecompCoalg M R) where
  comul := lift fun m => ∑ p ∈ mulAntidiagonal m, e p.1 ⊗ₜ[R] e p.2
  counit := lift fun m => if m = 1 then 1 else 0

@[simp]
theorem comul_e [Mul M] [One M] [HasMulAntidiagonal M] (m : M) :
    comul (R := R) (e m : DecompCoalg M R) = ∑ p ∈ mulAntidiagonal m, e p.1 ⊗ₜ[R] e p.2 :=
  lift_e _ _

@[simp]
theorem counit_e [Mul M] [One M] [HasMulAntidiagonal M] (m : M) :
    counit (R := R) (e m : DecompCoalg M R) = if m = 1 then 1 else 0 :=
  lift_e _ _

/-- **The decomposition coalgebra is a coalgebra.** Coassociativity is the associativity of
`M`, and the counit axioms are `1 * m = m = m * 1`. -/
instance instCoalgebra [Monoid M] [HasMulAntidiagonal M] : Coalgebra R (DecompCoalg M R) where
  coassoc := by
    refine hom_ext fun m => ?_
    simp only [LinearMap.comp_apply, comul_e, map_sum, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, sum_tmul, tmul_sum]
    simp_rw [sum_sigma']
    refine sum_bij (fun p _ ↦ ⟨(p.snd.1, p.snd.2 * p.fst.2), (p.snd.2, p.fst.2)⟩) ?_ ?_ ?_ ?_
    all_goals (intros; simp_all)
    all_goals grind
  rTensor_counit_comp_comul := by
    refine hom_ext fun m => ?_
    simp only [LinearMap.comp_apply, comul_e, map_sum, LinearMap.rTensor_tmul, counit_e,
      TensorProduct.mk_apply]
    rw [sum_eq_single (1, m)]
    · simp
    · rintro ⟨a, b⟩ hab hne
      rw [mem_mulAntidiagonal] at hab
      have ha : a ≠ 1 := by
        rintro rfl
        exact hne (by simp_all)
      simp [ha]
    · intro h
      exact absurd (by simp) h
  lTensor_counit_comp_comul := by
    refine hom_ext fun m => ?_
    simp only [LinearMap.comp_apply, comul_e, map_sum, LinearMap.lTensor_tmul, counit_e,
      LinearMap.flip_apply, TensorProduct.mk_apply]
    rw [sum_eq_single (m, 1)]
    · simp
    · rintro ⟨a, b⟩ hab hne
      rw [mem_mulAntidiagonal] at hab
      have hb : b ≠ 1 := by
        rintro rfl
        exact hne (by simp_all)
      simp [hb]
    · intro h
      exact absurd (by simp) h

/-! ## The convolution algebra is the total algebra -/

variable {A : Type*} [Semiring A] [Algebra R A]

/-- **The convolution algebra of the decomposition coalgebra of `M` is the total algebra of
`M`**: a linear map `f` corresponds to the function `m ↦ f (e m)`, and Mathlib's convolution
product `LinearMap.convMul` becomes `(f ⋆ g)(m) = ∑_{ab = m} f(a) g(b)`. -/
def convEquiv [Monoid M] [HasMulAntidiagonal M] :
    WithConv (DecompCoalg M R →ₗ[R] A) ≃+* TotalMonoidAlgebra A M where
  toFun f := .ofCoeff fun m => f.ofConv (e m)
  invFun x := toConv (lift x.coeff)
  left_inv f := by
    apply WithConv.ofConv_injective
    exact hom_ext fun m => by simp
  right_inv x := by
    apply TotalMonoidAlgebra.coeff_injective
    funext m
    simp
  map_mul' f g := by
    apply TotalMonoidAlgebra.coeff_injective
    funext m
    simp [LinearMap.convMul_apply, TotalMonoidAlgebra.coeff_mul]
  map_add' f g := rfl

@[simp]
theorem convEquiv_coeff [Monoid M] [HasMulAntidiagonal M] (f : WithConv (DecompCoalg M R →ₗ[R] A))
    (m : M) : (convEquiv f).coeff m = f.ofConv (e m) := rfl

end DecompCoalg

open DecompCoalg

/-! ## The multiplicative clock: the divisor coalgebra and Dirichlet convolution -/

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Arithmetic functions are the functions on `ℕ+`, and Dirichlet convolution is the product
of the total algebra of `(ℕ+, ×)`. -/
def arithmeticEquiv : ArithmeticFunction A ≃+* TotalMonoidAlgebra A ℕ+ where
  toFun f := .ofCoeff fun n => f n
  invFun x := ⟨fun k => if h : 0 < k then x.coeff ⟨k, h⟩ else 0, by simp⟩
  left_inv f := by
    ext k
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp
    · simp [h]
  right_inv x := by
    apply TotalMonoidAlgebra.coeff_injective
    funext n
    simp [n.pos]
    rfl
  map_mul' f g := by
    apply TotalMonoidAlgebra.coeff_injective
    funext n
    simp only [TotalMonoidAlgebra.coeff_mul, ArithmeticFunction.mul_apply]
    exact (sum_mulAntidiagonal_pnat n fun a b => f a * g b).symm
  map_add' f g := by
    apply TotalMonoidAlgebra.coeff_injective
    funext n
    simp

@[simp]
theorem arithmeticEquiv_coeff (f : ArithmeticFunction A) (n : ℕ+) :
    (arithmeticEquiv f).coeff n = f n := rfl

/-- **The Dirichlet algebra is the convolution algebra of the divisor coalgebra**
`Δ e_n = ∑_{de = n} e_d ⊗ e_e`: Dirichlet convolution of arithmetic functions is Mathlib's
convolution product of linear maps out of the divisor coalgebra. -/
def dirichletEquiv : WithConv (DecompCoalg ℕ+ R →ₗ[R] A) ≃+* ArithmeticFunction A :=
  convEquiv.trans arithmeticEquiv.symm

theorem dirichletEquiv_apply (f : WithConv (DecompCoalg ℕ+ R →ₗ[R] A)) (n : ℕ+) :
    dirichletEquiv f n = f.ofConv (e n) := by
  have h : arithmeticEquiv (dirichletEquiv f) = convEquiv f := arithmeticEquiv.apply_symm_apply _
  simpa using congrArg (fun x => TotalMonoidAlgebra.coeff x n) h

/-! ## The additive clock: the Cauchy coalgebra and power series -/

/-- Power series are the functions on `(ℕ, +)`, written multiplicatively, and the Cauchy
product is the product of its total algebra. -/
def powerSeriesEquiv : PowerSeries A ≃+* TotalMonoidAlgebra A (Multiplicative ℕ) where
  toFun F := .ofCoeff fun k => PowerSeries.coeff k.toAdd F
  invFun x := PowerSeries.mk fun n => x.coeff (Multiplicative.ofAdd n)
  left_inv F := by
    ext n
    simp
  right_inv x := by
    apply TotalMonoidAlgebra.coeff_injective
    funext k
    simp
  map_mul' F G := by
    apply TotalMonoidAlgebra.coeff_injective
    funext k
    simp only [TotalMonoidAlgebra.coeff_mul, PowerSeries.coeff_mul]
    refine (sum_nbij' (fun p => (p.1.toAdd, p.2.toAdd))
      (fun q => (Multiplicative.ofAdd q.1, Multiplicative.ofAdd q.2)) ?_ ?_ ?_ ?_ ?_).symm
    · intro p hp
      simp only [mem_mulAntidiagonal] at hp
      simp [← hp]
    · intro q hq
      simp only [mem_antidiagonal] at hq
      simp only [mem_mulAntidiagonal]
      rw [← ofAdd_add, hq, ofAdd_toAdd]
    · intro p _
      rfl
    · intro q _
      rfl
    · intro p _
      rfl
  map_add' F G := by
    apply TotalMonoidAlgebra.coeff_injective
    funext k
    simp

@[simp]
theorem powerSeriesEquiv_coeff (F : PowerSeries A) (k : Multiplicative ℕ) :
    (powerSeriesEquiv F).coeff k = PowerSeries.coeff k.toAdd F := rfl

/-- **The Cauchy algebra is the convolution algebra of the Cauchy coalgebra**
`Δ e_n = ∑_{a + b = n} e_a ⊗ e_b`: the product of power series is Mathlib's convolution
product of linear maps out of the Cauchy coalgebra. -/
def cauchyEquiv : WithConv (DecompCoalg (Multiplicative ℕ) R →ₗ[R] A) ≃+* PowerSeries A :=
  convEquiv.trans powerSeriesEquiv.symm

theorem coeff_cauchyEquiv (f : WithConv (DecompCoalg (Multiplicative ℕ) R →ₗ[R] A)) (n : ℕ) :
    PowerSeries.coeff n (cauchyEquiv f) = f.ofConv (e (Multiplicative.ofAdd n)) := by
  have h : powerSeriesEquiv (cauchyEquiv f) = convEquiv f := by simp [cauchyEquiv]
  simpa using congrArg (fun x => TotalMonoidAlgebra.coeff x (Multiplicative.ofAdd n)) h

/-! ## Factor-closed submonoids and the Bell map -/

section MapCoalgHom

variable {M N : Type*} [Monoid M] [HasMulAntidiagonal M] [DecidableEq M]
  [Monoid N] [HasMulAntidiagonal N] [DecidableEq N]

/-- **A factor-closed submonoid gives a coalgebra map.** If `φ : M →* N` is injective and every
factorisation `a * b = φ m` in `N` has both factors in the image of `φ`, then `e_m ↦ e_{φ m}` is
a map of coalgebras. -/
def mapCoalgHom (φ : M →* N) (hφ : Function.Injective φ)
    (hc : ∀ a b m, a * b = φ m → ∃ c d, φ c = a ∧ φ d = b) :
    DecompCoalg M R →ₗc[R] DecompCoalg N R where
  toLinearMap := lift fun m => e (φ m)
  counit_comp := hom_ext fun m => by
    simp [hφ.eq_iff' (map_one φ)]
  map_comp_comul := hom_ext fun m => by
    simp only [LinearMap.comp_apply, comul_e, lift_e, map_sum, TensorProduct.map_tmul]
    refine sum_bij (fun p _ => (φ p.1, φ p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_mulAntidiagonal] at hp ⊢
      rw [← map_mul, hp]
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (hφ h.1) (hφ h.2)
    · intro q hq
      rw [mem_mulAntidiagonal] at hq
      obtain ⟨c, d, hc', hd'⟩ := hc _ _ _ hq
      refine ⟨(c, d), ?_, by simp [hc', hd']⟩
      rw [mem_mulAntidiagonal]
      exact hφ (by rw [map_mul, hc', hd', hq])
    · intro p _
      rfl

@[simp]
theorem mapCoalgHom_e (φ : M →* N) (hφ : Function.Injective φ)
    (hc : ∀ a b m, a * b = φ m → ∃ c d, φ c = a ∧ φ d = b) (m : M) :
    mapCoalgHom (R := R) φ hφ hc (e m) = e (φ m) :=
  lift_e _ _

end MapCoalgHom

/-- The powers of a positive integer, `k ↦ p^k`, as a monoid map `(ℕ, +) → (ℕ+, ×)`. -/
def powHom (p : ℕ+) : Multiplicative ℕ →* ℕ+ := powersHom ℕ+ p

theorem powHom_apply (p : ℕ+) (k : Multiplicative ℕ) : powHom p k = p ^ k.toAdd := by
  simp [powHom]

theorem powHom_injective {p : ℕ+} (hp : (p : ℕ).Prime) : Function.Injective (powHom p) := by
  intro a b h
  rw [powHom_apply, powHom_apply, ← PNat.coe_inj, PNat.pow_coe, PNat.pow_coe] at h
  exact Multiplicative.toAdd.injective (Nat.pow_right_injective hp.two_le h)

/-- **Unique factorisation, in coalgebra form:** every factor of `p^k` is a power of `p`. -/
theorem powHom_factorClosed {p : ℕ+} (hp : (p : ℕ).Prime) (a b : ℕ+) (k : Multiplicative ℕ)
    (h : a * b = powHom p k) : ∃ c d, powHom p c = a ∧ powHom p d = b := by
  rw [powHom_apply, ← PNat.coe_inj, PNat.mul_coe, PNat.pow_coe] at h
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro _ h)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro_left _ h)
  refine ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd j, ?_, ?_⟩
  · rw [powHom_apply, ← PNat.coe_inj, PNat.pow_coe, hi, toAdd_ofAdd]
  · rw [powHom_apply, ← PNat.coe_inj, PNat.pow_coe, hj, toAdd_ofAdd]

/-- The inclusion of the Cauchy coalgebra of the powers of a prime `p` into the divisor
coalgebra, `e_k ↦ e_{p^k}`. -/
def bellCoalgHom {p : ℕ+} (hp : (p : ℕ).Prime) :
    DecompCoalg (Multiplicative ℕ) R →ₗc[R] DecompCoalg ℕ+ R :=
  mapCoalgHom (powHom p) (powHom_injective hp) (powHom_factorClosed hp)

/-- **The Bell map is dual to the inclusion of the powers of `p`.** For a linear map `f` out of
the divisor coalgebra, the Bell series at `p` of the arithmetic function of `f` is the power
series of `f` restricted, along `e_k ↦ e_{p^k}`, to the Cauchy coalgebra. Restriction along a
coalgebra map is an algebra map (`CoalgHom.convPrecomp`), so this recovers `bell_mul`. -/
theorem bell_eq_cauchyEquiv_convPrecomp {A : Type*} [CommRing A] [Algebra R A] {p : ℕ+}
    (hp : (p : ℕ).Prime) (f : WithConv (DecompCoalg ℕ+ R →ₗ[R] A)) :
    TauTrack.bell p (dirichletEquiv f) =
      cauchyEquiv ((bellCoalgHom (R := R) hp).convPrecomp f) := by
  ext k
  rw [TauTrack.coeff_bell, coeff_cauchyEquiv, CoalgHom.convPrecomp_apply_ofConv]
  have : ((p : ℕ) ^ k) = ((p ^ k : ℕ+) : ℕ) := (PNat.pow_coe p k).symm
  rw [this, dirichletEquiv_apply]
  simp [bellCoalgHom, powHom_apply]

end

end TauTrack.S73.DirichletCoalgebra
