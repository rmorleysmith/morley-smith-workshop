/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.GenusOneBSD.Selmer19a3
import TauTrack.TwistFamily.Twist19

/-!
# The 2-Selmer group of `M19`, `#Sel₂ = 2`, and `Ш(M19/ℚ)[2] = 0`

`M19 : y² = x³ − 2x² − 36x + 118` (`HeegnerBridge.Instances.M19`, `Δ = −2⁶ · 19³`), the quadratic
twist of `19a1` by `−8` (conductor `1216`), is already in characteristic-`≠ 2` normal form:
`M19⁄ℚ = modelM19 : Y² = f(X)` (`baseChange_M19`), with `f` irreducible and
`disc f = −2² · 19³`. Its étale algebra `A = ℚ[T]⧸(f)` is the cubic field of discriminant `−76`
of `GenusOneBSD.Cubic76`: `θ = (4T² + 9T − 120)/19` is an integer of minimal polynomial
`X³ + 2X² + 4X + 2` generating it (`exists_generator_modelM19`, `T = −4θ² − 5θ − 8`), the ring of
integers is a principal ideal domain, its unit rank is 1, and `(2) = (θ)³`.

* **Primes above 19.** `(19) = 𝔭² 𝔮` with `𝔭 = (θ + 3)` and `𝔮 = (4θ + 3)`, both of norm 19
  (`eq_of_nineteen_mem`); an integer outside `𝔭` and `𝔮` has norm prime to 19
  (`not_dvd_norm_of_notMem_nineteen`).
* **The 19-adic embedding.** Hensel's lemma gives the root `θ_𝔮 ≡ 4 (mod 19)` of
  `X³ + 2X² + 4X + 2` in `ℤ₁₉` (`thetaQ`), hence the root `e = −4θ_𝔮² − 5θ_𝔮 − 8 ≡ 3` of `f`
  (`eZ`) and the embedding `ev : A → ℚ₁₉`, `T ↦ e`, which sends `4θ + 3` to an element of
  valuation 1 and `θ + 3` to a unit: `ev` is the completion at `𝔮`.
* `additive_eq_of_two_primes`: in a Dedekind domain, an additive function on `Lˣ` that vanishes on
  integers outside two principal primes `(π₁)`, `(π₂)` is `c₁ v₁ + c₂ v₂`, with `cᵢ` its value at
  `πᵢ`. Applied to `v₁₉ ∘ N` (`c = (1, 1)`) and `v₁₉ ∘ ev` (`c = (0, 1)`), it yields
  `two_dvd_of_nineteen_mem`: a unit of square norm whose image under `ev` has even valuation has
  even valuation at `𝔭` and at `𝔮`.
* `selmerGroup₂_modelM19_le_selmerGroupA`: every 2-Selmer class is unramified outside `{2, 19}`
  (TauCeti); at the prime `(θ)` above 2, square norm alone forces even valuation
  (`two_dvd_of_two_mem`).
* **Local condition at `ℚ₁₉`** (`even_valuation_ev_of_localCondition`): `M19` has split
  multiplicative reduction of type `I₃` at 19, `f = (X − e) h` over `ℚ₁₉` with
  `h ≡ (X − 9)² (mod 19)`, and for every `(x, y) ∈ M19(ℚ₁₉)` with `x ≠ e` the valuation of `x − e`
  is even (`even_valuation_sub_eZ`); at `x = e` the Kummer image is `f'(e)`, a unit. So the
  `ev`-component of every class in the local image at 19 has even valuation.
* `selmerGroup₂_modelM19_le_selmerGroupA_empty`: hence **`Sel₂ ⊆ A(∅, 2)`**, the units modulo
  squares, of order 4 (`card_selmerGroupA_empty_modelM19`).
* `card_selmerGroup₂_modelM19_le_two`, `card_selmerGroup₂_M19_le_two`: the norm of `−1` is `−1`,
  not a square, so the norm kernel in `A(∅, 2)` has order 2 and **`#Sel₂ ≤ 2`**, for every
  auxiliary family `Loc`. No condition at `ℚ₂` or `ℝ` is used.
* Since `rank M19(ℚ) = 1` (`finrank_point_twist19_eq_one`), `2¹ · #M19(ℚ)[2] ≤ #Sel₂ ≤ 2`, giving:
  - `card_ker_nsmul_two_modelM19`, `card_selmerGroup₂_M19_eq_two`: **`M19(ℚ)[2] = 0`** and
    **`#Sel₂ = 2`**;
  - `sha_torsionBy_two_modelM19`, `sha_torsionBy_two_M19`: **`Ш(M19/ℚ)[2] = 0`**;
  - `sha_torsionBy_prime_M19`: with `sha_twist19_eq_bot`, **`Ш(M19/ℚ)[p] = 0` for every prime
    `p ≠ 3`**.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.GenusOneBSD
open TauTrack.HeegnerBridge.Instances (M19)
open TauCeti.NumberField (IntegralPrimitiveElement)
open scoped NumberField

namespace TauTrack.TwistFamily.ShaTwo19

/-! ### 1. The model `Y² = X³ − 2X² − 36X + 118` and its cubic field -/

/-- `M19⁄ℚ` itself: `Y² = f(X) = X³ − 2X² − 36X + 118`, already in characteristic-`≠ 2` normal
form. -/
abbrev modelM19 : WeierstrassCurve ℚ := ⟨0, -2, 0, -36, 118⟩

instance : modelM19.IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem Δ_modelM19 : modelM19.Δ = -438976 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance : modelM19.IsElliptic := by
  rw [isElliptic_iff, Δ_modelM19]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The base change of `M19` to `ℚ` is `modelM19`. -/
theorem baseChange_M19 : (M19⁄ℚ) = modelM19 := by
  ext <;> simp [WeierstrassCurve.baseChange]

instance : (M19⁄ℚ).IsCharNeTwoNF := baseChange_M19 ▸ inferInstance

theorem f_modelM19 : modelM19.toAffine.f = X ^ 3 + C (-2) * X ^ 2 + C (-36) * X + C 118 := rfl

theorem eval_f_modelM19 (x : ℚ) :
    modelM19.toAffine.f.eval x = x ^ 3 - 2 * x ^ 2 - 36 * x + 118 := by
  rw [f_modelM19]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

/-- `disc f = −2² · 19³ = −27436`. -/
theorem discr_f_modelM19 : modelM19.toAffine.f.discr = -(2 ^ 2 * 19 ^ 3) := by
  rw [f_modelM19, discr_of_degree_eq_three (by compute_degree <;> norm_num)]
  norm_num [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]

/-- `f` has no rational root: `(4x² + 9x − 120)/19` would be a root of `X³ + 2X² + 4X + 2`. -/
theorem eval_f_modelM19_ne_zero (x : ℚ) : modelM19.toAffine.f.eval x ≠ 0 := by
  rw [eval_f_modelM19]
  intro hx
  have hroot : IsRoot (X ^ 3 + 2 * X ^ 2 + 4 * X + 2 : ℚ[X]) ((4 * x ^ 2 + 9 * x - 120) / 19) := by
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_mul, eval_ofNat]
    linear_combination ((64 * x ^ 3 + 560 * x ^ 2 - 756 * x - 11359) / 6859) * hx
  have h1 := natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root irreducible_cubic76_rat hroot)
  have h3 : (X ^ 3 + 2 * X ^ 2 + 4 * X + 2 : ℚ[X]).natDegree = 3 := by compute_degree!
  rw [h3] at h1
  exact absurd h1 (by norm_num)

/-- `f` is irreducible over `ℚ`, so `A = ℚ[X]⧸(f)` is the cubic field of discriminant `−76`. -/
theorem irreducible_f_modelM19 : Irreducible modelM19.toAffine.f := by
  have hd : modelM19.toAffine.f.natDegree = 3 := natDegree_f _
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x hx => ?_
  exact eval_f_modelM19_ne_zero x hx

noncomputable instance : Unique modelM19.toAffine.f.Factors where
  default := ⟨_, irreducible_f_modelM19, monic_f _, dvd_rfl⟩
  uniq p := Subtype.ext <| eq_of_monic_of_associated p.monic (monic_f _) <|
    p.irreducible.associated_of_dvd irreducible_f_modelM19 p.dvd

theorem coe_factor_modelM19 (p : modelM19.toAffine.f.Factors) :
    (p : ℚ[X]) = X ^ 3 + C (-2) * X ^ 2 + C (-36) * X + C 118 := by
  rw [Subsingleton.elim p default]
  rfl

instance (p : modelM19.toAffine.f.Factors) : NumberField (AdjoinRoot (p : ℚ[X])) :=
  .of_module_finite ℚ _

theorem root_factor_modelM19_eq (p : modelM19.toAffine.f.Factors) :
    AdjoinRoot.root (p : ℚ[X]) ^ 3 - 2 * AdjoinRoot.root (p : ℚ[X]) ^ 2 -
      36 * AdjoinRoot.root (p : ℚ[X]) + 118 = 0 := by
  have h : aeval (AdjoinRoot.root (p : ℚ[X]))
      (X ^ 3 + C (-2) * X ^ 2 + C (-36) * X + C 118 : ℚ[X]) = 0 := by
    rw [← coe_factor_modelM19 p]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_mul, map_pow, aeval_X, map_neg, map_ofNat] at h
  linear_combination h

/-- **The generator `θ = (4T² + 9T − 120)/19` of the field factor**, an integer of minimal
polynomial `X³ + 2X² + 4X + 2` that generates the field (`T = −4θ² − 5θ − 8`). -/
theorem exists_generator_modelM19 (p : modelM19.toAffine.f.Factors) :
    ∃ θ : 𝓞 (AdjoinRoot (p : ℚ[X])), minpoly ℤ θ = X ^ 3 + 2 * X ^ 2 + 4 * X + 2 ∧
      Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} = ⊤ ∧
      (θ : AdjoinRoot (p : ℚ[X])) =
        (4 * AdjoinRoot.root (p : ℚ[X]) ^ 2 + 9 * AdjoinRoot.root (p : ℚ[X]) - 120) / 19 := by
  set r := AdjoinRoot.root (p : ℚ[X])
  have hr := root_factor_modelM19_eq p
  have hri : _root_.IsIntegral ℤ ((4 * r ^ 2 + 9 * r - 120) / 19) :=
    ⟨X ^ 3 + 2 * X ^ 2 + 4 * X + 2, by monicity!, by
      rw [← aeval_def]
      simp only [map_add, map_mul, map_pow, aeval_X, map_ofNat]
      linear_combination ((64 * r ^ 3 + 560 * r ^ 2 - 756 * r - 11359) / 6859) * hr⟩
  let θ : 𝓞 (AdjoinRoot (p : ℚ[X])) := ⟨(4 * r ^ 2 + 9 * r - 120) / 19, hri⟩
  have hθ : (θ : AdjoinRoot (p : ℚ[X])) = (4 * r ^ 2 + 9 * r - 120) / 19 := rfl
  refine ⟨θ, ?_, ?_, hθ⟩
  · have hroot : aeval (θ : AdjoinRoot (p : ℚ[X])) (X ^ 3 + 2 * X ^ 2 + 4 * X + 2 : ℤ[X]) = 0 := by
      simp only [map_add, map_mul, map_pow, aeval_X, map_ofNat, hθ]
      linear_combination ((64 * r ^ 3 + 560 * r ^ 2 - 756 * r - 11359) / 6859) * hr
    rw [← RingOfIntegers.minpoly_coe]
    exact eq_of_monic_of_associated (minpoly.monic (RingOfIntegers.isIntegral_coe θ))
      (by monicity!) ((minpoly.irreducible (RingOfIntegers.isIntegral_coe θ)).associated_of_dvd
        irreducible_cubic76_int
        (minpoly.isIntegrallyClosed_dvd (RingOfIntegers.isIntegral_coe θ) hroot))
  · have hrθ : r = aeval (θ : AdjoinRoot (p : ℚ[X])) (-4 * X ^ 2 - 5 * X - 8 : ℚ[X]) := by
      simp only [map_sub, map_mul, map_pow, aeval_X, map_neg, map_ofNat, hθ]
      linear_combination ((64 * r + 416) / 361) * hr
    have hgen : Algebra.adjoin ℚ {r} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe, hrθ]
    exact Polynomial.aeval_mem_adjoin_singleton ℚ _

/-! ### 2. Norms prime to `p` -/

/-- A finite commutative ring in which the prime `p` is a unit has order prime to `p`: an element
of additive order `p` (Cauchy) would be killed by the unit `p`. -/
theorem not_dvd_card_of_isUnit {Q : Type*} [CommRing Q] [Finite Q] {p : ℕ} [hp : Fact p.Prime]
    (h : IsUnit (p : Q)) : ¬ p ∣ Nat.card Q := by
  intro hd
  have := Fintype.ofFinite Q
  rw [Nat.card_eq_fintype_card] at hd
  obtain ⟨r, hr⟩ := exists_prime_addOrderOf_dvd_card p hd
  have hpr : (p : Q) * r = 0 := by rw [← nsmul_eq_mul, ← hr, addOrderOf_nsmul_eq_zero]
  rw [h.mul_right_eq_zero.mp hpr, addOrderOf_zero] at hr
  exact hp.out.ne_one hr.symm

/-- **Outside the primes above `p`, norms are prime to `p`.** If every maximal ideal of `𝓞 F`
containing `p` is `𝔭` or `𝔮`, then for `x ∉ 𝔭 ∪ 𝔮` the ideals `(x)` and `(p)` are coprime, `p` is a
unit in `𝓞 F ⧸ (x)`, and the order `|N x|` of that ring is prime to `p`. -/
theorem not_dvd_norm_of_notMem {F : Type*} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {𝔭 𝔮 : Ideal (𝓞 F)} (h : ∀ P : Ideal (𝓞 F), P.IsMaximal → (p : 𝓞 F) ∈ P → P = 𝔭 ∨ P = 𝔮)
    {x : 𝓞 F} (hx₁ : x ∉ 𝔭) (hx₂ : x ∉ 𝔮) : ¬ (p : ℤ) ∣ Algebra.norm ℤ x := by
  have hx0 : x ≠ 0 := fun h ↦ hx₁ (h ▸ 𝔭.zero_mem)
  have htop : Ideal.span {x} ⊔ Ideal.span {(p : 𝓞 F)} = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    have hpP : (p : 𝓞 F) ∈ P := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hxP : x ∈ P := hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self x))
    rcases h P hP hpP with rfl | rfl
    · exact hx₁ hxP
    · exact hx₂ hxP
  have hunit : IsUnit (p : 𝓞 F ⧸ Ideal.span {x}) := by
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at htop
    obtain ⟨a, ha, b, hb, hab⟩ := htop
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    have ha0 : Ideal.Quotient.mk (Ideal.span {x}) a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ c) ?_
    calc (p : 𝓞 F ⧸ Ideal.span {x}) * Ideal.Quotient.mk _ c =
          Ideal.Quotient.mk (Ideal.span {x}) (a + c * p) := by
          rw [map_add, ha0, zero_add, map_mul, map_natCast, mul_comm]
      _ = 1 := by rw [hab, map_one]
  have hfin : Finite (𝓞 F ⧸ Ideal.span {x}) := by
    rw [← Ideal.absNorm_ne_zero_iff, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hx0
  have hnd := not_dvd_card_of_isUnit hunit
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton] at hnd
  intro hd
  exact hnd (Int.natCast_dvd.mp hd)

/-! ### 3. The primes above 19 in the cubic field of discriminant `−76` -/

section Cubic

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
  (hmin : minpoly ℤ θ = X ^ 3 + 2 * X ^ 2 + 4 * X + 2)
  (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)

omit [NumberField K] in
theorem coe_add_three (x : 𝓞 K) : ((x + 3 : 𝓞 K) : K) = (x : K) + 3 := rfl

omit [NumberField K] in
theorem coe_four_mul_add_three (x : 𝓞 K) : ((4 * x + 3 : 𝓞 K) : K) = 4 * (x : K) + 3 := rfl

include hmin hgen

theorem norm_algebraMap_sub_generator (r : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ K r - (θ : K)) = r ^ 3 + 2 * r ^ 2 + 4 * r + 2 := by
  let t : IntegralPrimitiveElement K := ⟨θ, hgen⟩
  have h := PowerBasis.norm_algebraMap_sub_gen t.powerBasis r
  rw [t.powerBasis_gen, RingOfIntegers.minpoly_rat_coe, hmin] at h
  rw [show ((t.val : 𝓞 K) : K) = (θ : K) from rfl] at h
  simpa using h

theorem norm_generator_add_three : Algebra.norm ℚ ((θ : K) + 3) = 19 := by
  have h := norm_algebraMap_sub_generator hmin hgen (-3)
  have hneg := Algebra.norm_neg (R := ℚ) (algebraMap ℚ K (-3) - (θ : K))
  rw [Cubic76.finrank_eq_three hmin hgen, h] at hneg
  rw [show (θ : K) + 3 = -(algebraMap ℚ K (-3) - (θ : K)) by rw [map_neg, map_ofNat]; ring, hneg]
  norm_num

theorem norm_four_mul_generator_add_three : Algebra.norm ℚ (4 * (θ : K) + 3) = 19 := by
  have h := norm_algebraMap_sub_generator hmin hgen (-3 / 4)
  rw [show 4 * (θ : K) + 3 = algebraMap ℚ K (-4) * (algebraMap ℚ K (-3 / 4) - (θ : K)) by
      rw [mul_sub, ← map_mul]; simp; ring,
    map_mul, h, Algebra.norm_algebraMap, Cubic76.finrank_eq_three hmin hgen]
  norm_num

/-- `N(θ + 3) = 19` in `𝓞 K`. -/
theorem norm_int_generator_add_three : Algebra.norm ℤ (θ + 3) = 19 := by
  have h := norm_generator_add_three hmin hgen
  have h' : ((Algebra.norm ℤ (θ + 3) : ℤ) : ℚ) = 19 := by
    rw [Algebra.coe_norm_int]
    push_cast
    exact h
  exact_mod_cast h'

/-- `N(4θ + 3) = 19` in `𝓞 K`. -/
theorem norm_int_four_mul_generator_add_three : Algebra.norm ℤ (4 * θ + 3) = 19 := by
  have h := norm_four_mul_generator_add_three hmin hgen
  have h' : ((Algebra.norm ℤ (4 * θ + 3) : ℤ) : ℚ) = 19 := by
    rw [Algebra.coe_norm_int]
    push_cast
    exact h
  exact_mod_cast h'

omit hmin hgen in
/-- An element of norm 19 generates a maximal ideal. -/
theorem isMaximal_span_of_norm_eq {π : 𝓞 K} (h : Algebra.norm ℤ π = 19) :
    (Ideal.span {π} : Ideal (𝓞 K)).IsMaximal := by
  have hnorm : (Ideal.span {π} : Ideal (𝓞 K)).absNorm = 19 := by
    rw [Ideal.absNorm_span_singleton, h]
    rfl
  have hprime : (Ideal.span {π} : Ideal (𝓞 K)).IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (by rw [hnorm]; exact (by norm_num : Nat.Prime 19))
  have hne : (Ideal.span {π} : Ideal (𝓞 K)) ≠ ⊥ := by
    intro h
    simp [h] at hnorm
  exact hprime.isMaximal hne

/-- An element of norm 19 does not divide 9 (`N(9) = 729` is prime to 19). -/
theorem nine_notMem_span_of_norm_eq {π : 𝓞 K} (h : Algebra.norm ℤ π = 19) :
    (9 : 𝓞 K) ∉ Ideal.span {π} := by
  intro hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  have h9 : Algebra.norm ℤ (9 : 𝓞 K) = 729 := by
    rw [show (9 : 𝓞 K) = algebraMap ℤ (𝓞 K) 9 by simp, Algebra.norm_algebraMap,
      RingOfIntegers.rank, Cubic76.finrank_eq_three hmin hgen]
    norm_num
  have hN := congrArg (Algebra.norm ℤ) hc
  rw [map_mul, h, h9] at hN
  omega

/-- **The primes above 19**: `(θ + 3)²(4θ + 3) = 19(θ + 1)²`, so a prime containing 19 contains
`θ + 3` or `4θ + 3`, and equals the maximal ideal it generates. -/
theorem eq_of_nineteen_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h19 : (19 : 𝓞 K) ∈ P) :
    P = Ideal.span {θ + 3} ∨ P = Ideal.span {4 * θ + 3} := by
  have heq := Cubic76.generator_eq hmin
  have hprod : (θ + 3) ^ 2 * (4 * θ + 3) ∈ P := by
    have h := P.mul_mem_right ((θ + 1) ^ 2) h19
    convert h using 1
    linear_combination 4 * heq
  rcases hP.mem_or_mem hprod with h1 | h2
  · left
    exact ((isMaximal_span_of_norm_eq (norm_int_generator_add_three hmin hgen)).eq_of_le
      hP.ne_top ((Ideal.span_singleton_le_iff_mem P).mpr (hP.mem_of_pow_mem 2 h1))).symm
  · right
    exact ((isMaximal_span_of_norm_eq (norm_int_four_mul_generator_add_three hmin hgen)).eq_of_le
      hP.ne_top ((Ideal.span_singleton_le_iff_mem P).mpr h2)).symm

/-- `θ + 3 ∉ (4θ + 3)`: otherwise `9 = 4(θ + 3) − (4θ + 3)` would be in `(4θ + 3)`. -/
theorem generator_add_three_notMem : θ + 3 ∉ Ideal.span {4 * θ + 3} := by
  intro h
  refine nine_notMem_span_of_norm_eq hmin hgen (norm_int_four_mul_generator_add_three hmin hgen) ?_
  have h9 := Ideal.sub_mem _ (Ideal.mul_mem_left _ 4 h)
    (Ideal.mem_span_singleton_self (4 * θ + 3))
  convert h9 using 1
  ring

/-- `4θ + 3 ∉ (θ + 3)`. -/
theorem four_mul_generator_add_three_notMem : 4 * θ + 3 ∉ Ideal.span {θ + 3} := by
  intro h
  refine nine_notMem_span_of_norm_eq hmin hgen (norm_int_generator_add_three hmin hgen) ?_
  have h9 := Ideal.sub_mem _ (Ideal.mul_mem_left _ 4 (Ideal.mem_span_singleton_self (θ + 3))) h
  convert h9 using 1
  ring

/-- **Outside `(θ + 3)` and `(4θ + 3)`, norms are prime to 19.** -/
theorem not_dvd_norm_of_notMem_nineteen {x : 𝓞 K} (h₁ : x ∉ Ideal.span {θ + 3})
    (h₂ : x ∉ Ideal.span {4 * θ + 3}) : ¬ (19 : ℤ) ∣ Algebra.norm ℤ x := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have h := not_dvd_norm_of_notMem (p := 19)
    (fun P hP h19 ↦ eq_of_nineteen_mem hmin hgen hP.isPrime (by simpa using h19)) h₁ h₂
  exact_mod_cast h

end Cubic

/-! ### 4. The 19-adic root `θ_𝔮 ≡ 4` and the embedding `ev : K → ℚ₁₉` -/

section Nineteen

local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

theorem toZMod_eq_zero_iff_norm_lt_one (x : ℤ_[19]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

theorem toZMod_ne_zero_iff_norm_eq_one (x : ℤ_[19]) :
    PadicInt.toZMod x ≠ 0 ↔ ‖x‖ = 1 := by
  rw [ne_eq, toZMod_eq_zero_iff_norm_lt_one]
  exact ⟨fun h => le_antisymm (PadicInt.norm_le_one x) (not_lt.mp h),
    fun h => by rw [h]; exact lt_irrefl _⟩

/-- Nonzero 19-adic numbers of equal norm have equal valuation. -/
theorem valuation_eq_of_norm_eq {a b : ℚ_[19]} (ha : a ≠ 0) (hb : b ≠ 0) (h : ‖a‖ = ‖b‖) :
    a.valuation = b.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation ha, Padic.norm_eq_zpow_neg_valuation hb] at h
  have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < ((19 : ℕ) : ℝ)) (by norm_num) h
  simpa using this

theorem valuation_eq_zero_of_norm_eq_one {a : ℚ_[19]} (h : ‖a‖ = 1) : a.valuation = 0 := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact zero_ne_one h
  rw [valuation_eq_of_norm_eq ha one_ne_zero (by rw [h, norm_one]), Padic.valuation_one]

/-- A 19-adic integer with nonzero residue has valuation 0. -/
theorem valuation_coe_eq_zero_of_toZMod_ne_zero {x : ℤ_[19]} (h : PadicInt.toZMod x ≠ 0) :
    Padic.valuation (x : ℚ_[19]) = 0 :=
  valuation_eq_zero_of_norm_eq_one ((toZMod_ne_zero_iff_norm_eq_one x).mp h)

theorem valuation_nineteen : Padic.valuation (19 : ℚ_[19]) = 1 := by
  have h := Padic.valuation_p (p := 19)
  rwa [Nat.cast_ofNat] at h

/-- An algebraic integer of `ℚ₁₉` lies in `ℤ₁₉`. -/
theorem norm_le_one_of_isIntegral {z : ℚ_[19]} (hz : IsIntegral ℤ z) : ‖z‖ ≤ 1 := by
  have hz' : IsIntegral ℤ_[19] z := hz.tower_top
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz'
  exact y.norm_le_one

/-- `θ_𝔮 ∈ ℤ₁₉`: the simple root of `X³ + 2X² + 4X + 2` congruent to 4 (Hensel). -/
theorem exists_theta19 :
    ∃ z : ℤ_[19], z ^ 3 + 2 * z ^ 2 + 4 * z + 2 = 0 ∧ PadicInt.toZMod z = 4 := by
  let F : Polynomial ℤ_[19] := X ^ 3 + 2 * X ^ 2 + 4 * X + 2
  have hFa : ‖F.aeval (4 : ℤ_[19])‖ < 1 := by
    refine (toZMod_eq_zero_iff_norm_lt_one _).mp ?_
    simp only [F, map_add, map_mul, map_pow, aeval_X, map_ofNat]
    decide
  have hderiv : F.derivative.aeval (4 : ℤ_[19]) = 68 := by
    simp [F]
    norm_num
  have hd_one : ‖F.derivative.aeval (4 : ℤ_[19])‖ = 1 := by
    rw [hderiv]
    refine (toZMod_ne_zero_iff_norm_eq_one _).mp ?_
    simp only [map_ofNat]
    decide
  have hnorm : ‖F.aeval (4 : ℤ_[19])‖ < ‖F.derivative.aeval (4 : ℤ_[19])‖ ^ 2 := by
    rw [hd_one, one_pow]
    exact hFa
  obtain ⟨z, hz, hdist, -⟩ := hensels_lemma hnorm
  refine ⟨z, ?_, ?_⟩
  · simp only [F, map_add, map_mul, map_pow, aeval_X, map_ofNat] at hz
    linear_combination hz
  · rw [hd_one] at hdist
    have h0 : PadicInt.toZMod (z - 4) = 0 := (toZMod_eq_zero_iff_norm_lt_one _).mpr hdist
    rw [map_sub, map_ofNat, sub_eq_zero] at h0
    exact h0

/-- The root `θ_𝔮 ∈ ℤ₁₉` of `X³ + 2X² + 4X + 2` with `θ_𝔮 ≡ 4 (mod 19)`. -/
noncomputable def thetaQ : ℤ_[19] := exists_theta19.choose

theorem thetaQ_eq : thetaQ ^ 3 + 2 * thetaQ ^ 2 + 4 * thetaQ + 2 = 0 :=
  exists_theta19.choose_spec.1

theorem toZMod_thetaQ : PadicInt.toZMod thetaQ = 4 := exists_theta19.choose_spec.2

theorem coe_thetaQ_eq :
    (thetaQ : ℚ_[19]) ^ 3 + 2 * (thetaQ : ℚ_[19]) ^ 2 + 4 * (thetaQ : ℚ_[19]) + 2 = 0 := by
  have h := congrArg ((↑) : ℤ_[19] → ℚ_[19]) thetaQ_eq
  push_cast at h
  exact h

/-- The simple root `e = −4θ_𝔮² − 5θ_𝔮 − 8 ∈ ℤ₁₉` of `f`, `e ≡ 3 (mod 19)`. -/
noncomputable def eZ : ℤ_[19] := -4 * thetaQ ^ 2 - 5 * thetaQ - 8

theorem eZ_eq : eZ ^ 3 - 2 * eZ ^ 2 - 36 * eZ + 118 = 0 := by
  unfold eZ
  linear_combination (-64 * thetaQ ^ 3 - 112 * thetaQ ^ 2 - 236 * thetaQ - 117) * thetaQ_eq

theorem toZMod_eZ : PadicInt.toZMod eZ = 3 := by
  unfold eZ
  simp only [map_sub, map_mul, map_neg, map_pow, map_ofNat, toZMod_thetaQ]
  decide

theorem coe_eZ : (eZ : ℚ_[19]) =
    -4 * (thetaQ : ℚ_[19]) ^ 2 - 5 * (thetaQ : ℚ_[19]) - 8 := by
  unfold eZ
  simp only [PadicInt.coe_sub, PadicInt.coe_neg, PadicInt.coe_mul, PadicInt.coe_pow]
  rfl

theorem coe_eZ_eq : (eZ : ℚ_[19]) ^ 3 - 2 * (eZ : ℚ_[19]) ^ 2 - 36 * (eZ : ℚ_[19]) + 118 = 0 := by
  have h := congrArg ((↑) : ℤ_[19] → ℚ_[19]) eZ_eq
  push_cast at h
  exact h

/-- `v₁₉(4θ_𝔮 + 3) = 1`: `z = 4θ_𝔮 + 3` satisfies `z (z² − z + 43) = 19 + 64 g(θ_𝔮) = 19`, and the
second factor is `≡ 43 ≢ 0`. -/
theorem valuation_four_mul_thetaQ_add_three :
    Padic.valuation (4 * (thetaQ : ℚ_[19]) + 3) = 1 := by
  set w : ℤ_[19] := (4 * thetaQ + 3) ^ 2 - (4 * thetaQ + 3) + 43 with hw_def
  have hzw : (4 * thetaQ + 3) * w = 19 := by
    rw [hw_def]
    linear_combination 64 * thetaQ_eq
  have hw : PadicInt.toZMod w ≠ 0 := by
    rw [hw_def]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, toZMod_thetaQ]
    decide
  have hzw' : (4 * (thetaQ : ℚ_[19]) + 3) * (w : ℚ_[19]) = 19 := by
    have h := congrArg ((↑) : ℤ_[19] → ℚ_[19]) hzw
    push_cast at h
    exact h
  have h19 : (19 : ℚ_[19]) ≠ 0 := by norm_num
  have hz0 : 4 * (thetaQ : ℚ_[19]) + 3 ≠ 0 := left_ne_zero_of_mul (hzw' ▸ h19)
  have hw0 : (w : ℚ_[19]) ≠ 0 := right_ne_zero_of_mul (hzw' ▸ h19)
  have h := congrArg Padic.valuation hzw'
  rw [Padic.valuation_mul hz0 hw0, valuation_coe_eq_zero_of_toZMod_ne_zero hw, add_zero,
    valuation_nineteen] at h
  exact h

/-- `θ_𝔮 + 3 ≡ 7` is a 19-adic unit. -/
theorem valuation_thetaQ_add_three : Padic.valuation ((thetaQ : ℚ_[19]) + 3) = 0 := by
  have h := valuation_coe_eq_zero_of_toZMod_ne_zero (x := thetaQ + 3) (by
    simp only [map_add, map_ofNat, toZMod_thetaQ]
    decide)
  push_cast at h
  exact h

/-- The embedding `ev : K → ℚ₁₉`, `T ↦ e`, of the field factor (the place `𝔮` above 19). -/
noncomputable def ev (p : modelM19.toAffine.f.Factors) : AdjoinRoot (p : ℚ[X]) →+* ℚ_[19] :=
  AdjoinRoot.lift (algebraMap ℚ ℚ_[19]) (eZ : ℚ_[19]) (by
    rw [coe_factor_modelM19 p]
    simp only [eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C]
    simp only [map_neg, map_ofNat]
    linear_combination coe_eZ_eq)

theorem ev_root (p : modelM19.toAffine.f.Factors) :
    ev p (AdjoinRoot.root (p : ℚ[X])) = (eZ : ℚ_[19]) :=
  AdjoinRoot.lift_root _

/-- `ev θ = θ_𝔮`: `4e² + 9e − 120 − 19θ_𝔮 = (64θ_𝔮 + 32) g(θ_𝔮)`. -/
theorem ev_generator (p : modelM19.toAffine.f.Factors) {θ : AdjoinRoot (p : ℚ[X])}
    (hθ : θ = (4 * AdjoinRoot.root (p : ℚ[X]) ^ 2 + 9 * AdjoinRoot.root (p : ℚ[X]) - 120) / 19) :
    ev p θ = (thetaQ : ℚ_[19]) := by
  rw [hθ, map_div₀, map_sub, map_add, map_mul, map_mul, map_pow, ev_root]
  simp only [map_ofNat]
  rw [div_eq_iff (by norm_num), coe_eZ]
  linear_combination (64 * (thetaQ : ℚ_[19]) + 32) * coe_thetaQ_eq

theorem norm_ev_le_one (p : modelM19.toAffine.f.Factors) (a : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
    ‖ev p (a : AdjoinRoot (p : ℚ[X]))‖ ≤ 1 :=
  norm_le_one_of_isIntegral ((RingOfIntegers.isIntegral_coe a).map (ev p).toIntAlgHom)

/-- `ev` on the ring of integers, with values in `ℤ₁₉`. -/
noncomputable def evO (p : modelM19.toAffine.f.Factors) :
    𝓞 (AdjoinRoot (p : ℚ[X])) →+* ℤ_[19] where
  toFun a := ⟨ev p (a : AdjoinRoot (p : ℚ[X])), norm_ev_le_one p a⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp only [map_mul]; rfl
  map_zero' := by ext; simp
  map_add' a b := by ext; simp only [map_add]; rfl

theorem coe_evO (p : modelM19.toAffine.f.Factors) (a : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
    (evO p a : ℚ_[19]) = ev p (a : AdjoinRoot (p : ℚ[X])) := rfl

/-- **Outside `𝔮 = (4θ + 3)`, `ev` takes unit values**: `ya + c(4θ + 3) = 1` and `4θ_𝔮 + 3 ≡ 0`. -/
theorem valuation_ev_eq_zero_of_notMem (p : modelM19.toAffine.f.Factors)
    {θ : 𝓞 (AdjoinRoot (p : ℚ[X]))} (hmin : minpoly ℤ θ = X ^ 3 + 2 * X ^ 2 + 4 * X + 2)
    (hgen : Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} = ⊤)
    (hθ : ev p (θ : AdjoinRoot (p : ℚ[X])) = (thetaQ : ℚ_[19]))
    {a : 𝓞 (AdjoinRoot (p : ℚ[X]))} (ha : a ∉ Ideal.span {4 * θ + 3}) :
    Padic.valuation (ev p (a : AdjoinRoot (p : ℚ[X]))) = 0 := by
  have hθO : evO p θ = thetaQ := Subtype.ext hθ
  obtain ⟨y, i, hi, hyi⟩ :=
    (isMaximal_span_of_norm_eq (norm_int_four_mul_generator_add_three hmin hgen)).exists_inv ha
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hi
  have h := congrArg (fun z ↦ PadicInt.toZMod (evO p z)) hyi
  simp only [map_add, map_mul, map_ofNat, map_one, hθO, toZMod_thetaQ] at h
  have h0 : PadicInt.toZMod (evO p a) ≠ 0 := by
    intro h0
    rw [h0] at h
    revert h
    generalize PadicInt.toZMod (evO p y) = s
    generalize PadicInt.toZMod (evO p c) = t
    intro h
    have h43 : (4 * 4 + 3 : ZMod 19) = 0 := by decide
    rw [h43, mul_zero, mul_zero, zero_add] at h
    exact zero_ne_one h
  rw [← coe_evO]
  exact valuation_coe_eq_zero_of_toZMod_ne_zero h0

end Nineteen

/-! ### 5. Valuations at two principal primes, read off an additive function -/

section TwoPrimes

variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L]

private theorem additive_one {ν : L → ℤ}
    (hν : ∀ x y : L, x ≠ 0 → y ≠ 0 → ν (x * y) = ν x + ν y) : ν 1 = 0 := by
  have h := hν 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h
  omega

private theorem additive_pow {ν : L → ℤ}
    (hν : ∀ x y : L, x ≠ 0 → y ≠ 0 → ν (x * y) = ν x + ν y) {x : L} (hx : x ≠ 0) (n : ℕ) :
    ν (x ^ n) = n * ν x := by
  induction n with
  | zero => simp [additive_one hν]
  | succ n ih =>
    rw [pow_succ, hν _ _ (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

/-- `x = π₁ⁱ π₂ʲ a` with `a` outside both primes. -/
private theorem exists_pow_pow_mul (w₁ w₂ : HeightOneSpectrum B) {π₁ π₂ : B}
    (h₁ : w₁.asIdeal = Ideal.span {π₁}) (h₂ : w₂.asIdeal = Ideal.span {π₂}) {x : B}
    (hx : x ≠ 0) :
    ∃ i j : ℕ, ∃ a : B, x = π₁ ^ i * π₂ ^ j * a ∧ a ∉ w₁.asIdeal ∧ a ∉ w₂.asIdeal := by
  have hπu : ∀ (w : HeightOneSpectrum B) {π : B}, w.asIdeal = Ideal.span {π} → ¬IsUnit π := by
    intro w π hπ hu
    exact w.isPrime.ne_top (by rw [hπ, Ideal.span_singleton_eq_top]; exact hu)
  obtain ⟨b, hxb, hnb⟩ :=
    (FiniteMultiplicity.of_not_isUnit (hπu w₁ h₁) hx).exists_eq_pow_mul_and_not_dvd
  generalize multiplicity π₁ x = i at hxb
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hxb
    exact hx hxb
  obtain ⟨a, hba, hna⟩ :=
    (FiniteMultiplicity.of_not_isUnit (hπu w₂ h₂) hb0).exists_eq_pow_mul_and_not_dvd
  generalize multiplicity π₂ b = j at hba
  refine ⟨i, j, a, ?_, ?_, ?_⟩
  · rw [hxb, hba, mul_assoc]
  · rw [h₁, Ideal.mem_span_singleton]
    intro hd
    exact hnb (hba ▸ dvd_mul_of_dvd_right hd _)
  · rwa [h₂, Ideal.mem_span_singleton]

private theorem valuation_pow_pow_mul (w₁ : HeightOneSpectrum B) {π₁ π₂ : B}
    (h₁ : w₁.asIdeal = Ideal.span {π₁}) (h₂₁ : π₂ ∉ w₁.asIdeal) {a : B}
    (ha : a ∉ w₁.asIdeal) (i j : ℕ) :
    w₁.valuation L (algebraMap B L (π₁ ^ i * π₂ ^ j * a)) = WithZero.exp (-(i : ℤ)) := by
  have hπ0 : π₁ ≠ 0 := by
    rintro rfl
    exact w₁.ne_bot (by rw [h₁, Ideal.span_singleton_eq_bot])
  simp only [map_mul, map_pow]
  rw [(w₁.valuation_eq_one_iff_notMem (K := L)).mpr h₂₁,
    (w₁.valuation_eq_one_iff_notMem (K := L)).mpr ha, w₁.valuation_of_algebraMap,
    w₁.intValuation_singleton hπ0 h₁, one_pow, mul_one, mul_one, ← WithZero.exp_nsmul]
  simp

/-- **Two principal primes and an additive function.** Let `w₁ = (π₁)`, `w₂ = (π₂)` be distinct
principal primes of `B` and `ν : L → ℤ` additive on nonzero elements, with `ν π₁ = c₁`,
`ν π₂ = c₂`, and `ν a = 0` for `a ∈ B` outside `w₁` and `w₂`. Then
`ν u = c₁ v_{w₁}(u) + c₂ v_{w₂}(u)` for every `u ∈ Lˣ`. -/
theorem additive_eq_of_two_primes (w₁ w₂ : HeightOneSpectrum B) {π₁ π₂ : B}
    (h₁ : w₁.asIdeal = Ideal.span {π₁}) (h₂ : w₂.asIdeal = Ideal.span {π₂})
    (h₂₁ : π₂ ∉ w₁.asIdeal) (h₁₂ : π₁ ∉ w₂.asIdeal)
    {ν : L → ℤ} (hν : ∀ x y : L, x ≠ 0 → y ≠ 0 → ν (x * y) = ν x + ν y) {c₁ c₂ : ℤ}
    (hν₁ : ν (algebraMap B L π₁) = c₁) (hν₂ : ν (algebraMap B L π₂) = c₂)
    (hνa : ∀ a : B, a ∉ w₁.asIdeal → a ∉ w₂.asIdeal → ν (algebraMap B L a) = 0) (u : Lˣ) :
    ν u = -c₁ * Multiplicative.toAdd (w₁.valuationOfNeZero u) -
      c₂ * Multiplicative.toAdd (w₂.valuationOfNeZero u) := by
  have hinj := IsFractionRing.injective B L
  have hne : ∀ b : B, b ≠ 0 → algebraMap B L b ≠ 0 := fun b hb ↦ (map_ne_zero_iff _ hinj).mpr hb
  have key : ∀ x : B, x ≠ 0 → ∃ i j : ℕ,
      w₁.valuation L (algebraMap B L x) = WithZero.exp (-(i : ℤ)) ∧
      w₂.valuation L (algebraMap B L x) = WithZero.exp (-(j : ℤ)) ∧
      ν (algebraMap B L x) = c₁ * i + c₂ * j := by
    intro x hx
    obtain ⟨i, j, a, rfl, ha₁, ha₂⟩ := exists_pow_pow_mul w₁ w₂ h₁ h₂ hx
    have hπ₁ : π₁ ≠ 0 := by
      rintro rfl
      exact h₁₂ w₂.asIdeal.zero_mem
    have hπ₂ : π₂ ≠ 0 := by
      rintro rfl
      exact h₂₁ w₁.asIdeal.zero_mem
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact ha₁ w₁.asIdeal.zero_mem
    refine ⟨i, j, valuation_pow_pow_mul w₁ h₁ h₂₁ ha₁ i j, ?_, ?_⟩
    · rw [show π₁ ^ i * π₂ ^ j * a = π₂ ^ j * π₁ ^ i * a by ring]
      exact valuation_pow_pow_mul w₂ h₂ h₁₂ ha₂ j i
    · rw [map_mul, map_mul, map_pow, map_pow,
        hν _ _ (mul_ne_zero (pow_ne_zero _ (hne _ hπ₁)) (pow_ne_zero _ (hne _ hπ₂))) (hne _ ha0),
        hν _ _ (pow_ne_zero _ (hne _ hπ₁)) (pow_ne_zero _ (hne _ hπ₂)),
        additive_pow hν (hne _ hπ₁), additive_pow hν (hne _ hπ₂), hν₁, hν₂, hνa a ha₁ ha₂]
      ring
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := B) (u : L)
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hyL := hne y hy0
  have hxL : algebraMap B L x ≠ 0 := by
    intro h
    rw [h, zero_div] at hxy
    exact u.ne_zero hxy.symm
  have hx0 : x ≠ 0 := fun h ↦ hxL (by rw [h, map_zero])
  have hmul : (u : L) * algebraMap B L y = algebraMap B L x := by
    rw [← hxy, div_mul_cancel₀ _ hyL]
  obtain ⟨ix, jx, hv₁x, hv₂x, hνx⟩ := key x hx0
  obtain ⟨iy, jy, hv₁y, hv₂y, hνy⟩ := key y hy0
  have hn : ν (u : L) + ν (algebraMap B L y) = ν (algebraMap B L x) := by
    rw [← hν _ _ u.ne_zero hyL, hmul]
  have hv : ∀ (w : HeightOneSpectrum B) (i j : ℕ),
      w.valuation L (algebraMap B L x) = WithZero.exp (-(i : ℤ)) →
      w.valuation L (algebraMap B L y) = WithZero.exp (-(j : ℤ)) →
      Multiplicative.toAdd (w.valuationOfNeZero u) = (j : ℤ) - i := by
    intro w i j hx hy
    have h : w.valuation L (u : L) * WithZero.exp (-(j : ℤ)) = WithZero.exp (-(i : ℤ)) := by
      rw [← hx, ← hy, ← map_mul, hmul]
    have hm : ((w.valuationOfNeZero u : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
        WithZero.exp (Multiplicative.toAdd (w.valuationOfNeZero u)) := rfl
    rw [← w.valuationOfNeZero_eq u, hm, ← WithZero.exp_add, WithZero.exp_inj] at h
    omega
  rw [hv w₁ ix iy hv₁x hv₁y, hv w₂ jx jy hv₂x hv₂y]
  linear_combination hn + hνx - hνy

end TwoPrimes

/-! ### 6. Every 2-Selmer class is unramified outside `{2, 19}`; the primes above 2 and 19 -/

/-- The places `2` and `19` of `ℚ`. -/
def placesTwoNineteen : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | (2 : 𝓞 ℚ) ∈ v.asIdeal ∨ (19 : 𝓞 ℚ) ∈ v.asIdeal}

theorem valuation_two_of_notMem_2_19 {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesTwoNineteen) : v.valuation ℚ 2 = 1 := by
  rw [← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 2, v.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  exact fun h => hv (Or.inl h)

theorem valuation_nineteen_of_notMem_2_19 {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesTwoNineteen) : v.valuation ℚ 19 = 1 := by
  rw [← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 19, v.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  exact fun h => hv (Or.inr h)

/-- Every 2-Selmer class of `modelM19` is unramified outside `{2, 19}`. -/
theorem selmerGroup₂_modelM19_le_selmerGroupA {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    modelM19.toAffine.selmerGroup₂ (𝓞 ℚ) Loc ≤
      modelM19.toAffine.selmerGroupA (𝓞 ℚ) placesTwoNineteen := by
  refine modelM19.toAffine.selmerGroup₂_le_selmerGroupA Loc
    (S := placesTwoNineteen) ?_ ?_ ?_ ?_
  · intro v _
    change v.valuation ℚ (-2) ≤ 1
    rw [Valuation.map_neg, ← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 2, v.valuation_of_algebraMap]
    exact v.intValuation_le_one 2
  · intro v _
    change v.valuation ℚ (-36) ≤ 1
    rw [Valuation.map_neg, ← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 36, v.valuation_of_algebraMap]
    exact v.intValuation_le_one 36
  · intro v _
    change v.valuation ℚ 118 ≤ 1
    rw [← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 118, v.valuation_of_algebraMap]
    exact v.intValuation_le_one 118
  · intro v hv
    rw [discr_f_modelM19, Valuation.map_neg, map_mul, map_pow, map_pow,
      valuation_two_of_notMem_2_19 hv, valuation_nineteen_of_notMem_2_19 hv]
    simp only [one_pow, mul_one]
    exact WithZero.exp_le_one_iff.mpr (by norm_num)

/-- TauCeti's factor ring is also the integral closure of `ℤ` in the field factor. -/
instance isIntegralClosure_factor_modelM19 (p : modelM19.toAffine.f.Factors) :
    IsIntegralClosure (modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ℤ
      (AdjoinRoot (p : ℚ[X])) := by
  have : IsIntegralClosure (modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (𝓞 ℚ)
      (AdjoinRoot (p : ℚ[X])) := integralClosure.isIntegralClosure _ _
  exact TauCeti.IsIntegralClosure.tower_bot (A := 𝓞 ℚ)

/-- The factor ring is `𝓞 K`. -/
noncomputable def factorEquivM19 (p : modelM19.toAffine.f.Factors) :
    modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) p ≃+* 𝓞 (AdjoinRoot (p : ℚ[X])) :=
  (IsIntegralClosure.equiv ℤ (modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
    (AdjoinRoot (p : ℚ[X])) (𝓞 (AdjoinRoot (p : ℚ[X])))).toRingEquiv

theorem algebraMap_factorEquivM19 (p : modelM19.toAffine.f.Factors)
    (b : modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :
    algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X])) (factorEquivM19 p b) =
      algebraMap (modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X])) b :=
  IsIntegralClosure.algebraMap_equiv ℤ _ (AdjoinRoot (p : ℚ[X])) _ b

/-- **The parity at the prime above 2**, for a class of square norm (`(θ)` is the only prime above
2, of norm 2). -/
theorem two_dvd_of_two_mem (p : modelM19.toAffine.f.Factors)
    (w : HeightOneSpectrum (modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (h2w : (2 : modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal)
    (u : (AdjoinRoot (p : ℚ[X]))ˣ) (hu : IsSquare (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨θ, hmin, hgen, -⟩ := exists_generator_modelM19 p
  let e := factorEquivM19 p
  have he := algebraMap_factorEquivM19 p
  have hθw : w.asIdeal = Ideal.span {e.symm θ} := by
    have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
    have h2 : (2 : 𝓞 (AdjoinRoot (p : ℚ[X]))) ∈ w.asIdeal.map e := by
      have h := Ideal.mem_map_of_mem e h2w
      rwa [map_ofNat] at h
    have hspan := Cubic76.eq_span_generator_of_two_mem hmin hgen hP h2
    calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
      _ = Ideal.span {e.symm θ} := by rw [hspan, Ideal.map_span, Set.image_singleton]
  refine TauTrack.S51.two_dvd_toAdd_valuationOfNeZero_of_isSquare w hθw ?_ (fun a ha ↦ ?_) u hu
  · rw [← he, RingEquiv.apply_symm_apply]
    change padicValRat 2 (Algebra.norm ℚ (θ : AdjoinRoot (p : ℚ[X]))) = 1
    rw [← Algebra.coe_norm_int, Cubic76.norm_generator hmin hgen,
      show ((-2 : ℤ) : ℚ) = -(2 : ℚ) by norm_num, padicValRat.neg]
    exact padicValRat.self (by norm_num)
  · have ha' : e a ∉ Ideal.span {θ} := fun h ↦ ha <| by
      rw [hθw, Ideal.mem_span_singleton]
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h
      exact ⟨e.symm c, by rw [← map_mul, ← hc, RingEquiv.symm_apply_apply]⟩
    rw [← he]
    change padicValRat 2 (Algebra.norm ℚ ((e a : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
      AdjoinRoot (p : ℚ[X]))) = 0
    rw [← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]
    refine padicValInt.eq_zero_of_not_dvd fun h ↦ ?_
    exact (Int.not_even_iff_odd.mpr (Cubic76.odd_norm_of_notMem_span_generator hmin hgen ha'))
      (even_iff_two_dvd.mpr (by exact_mod_cast h))

/-- **The parity at the primes above 19.** The primes of the factor ring above 19 are
`𝔭 = (θ + 3)` and `𝔮 = (4θ + 3)`. The 19-adic valuation of the norm is `v_𝔭 + v_𝔮`, and the
19-adic valuation of `ev` is `v_𝔮` (`additive_eq_of_two_primes`). So a unit of square norm whose
image under `ev` has even valuation has even valuation at both. -/
theorem two_dvd_of_nineteen_mem (p : modelM19.toAffine.f.Factors)
    (w : HeightOneSpectrum (modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (h19w : (19 : modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal)
    (u : (AdjoinRoot (p : ℚ[X]))ˣ) (hN : IsSquare (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X]))))
    (hE : Even (Padic.valuation (ev p (u : AdjoinRoot (p : ℚ[X]))))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  obtain ⟨θ, hmin, hgen, hθ⟩ := exists_generator_modelM19 p
  have hevθ := ev_generator p hθ
  let e := factorEquivM19 p
  have he : ∀ b : modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) p,
      algebraMap (modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X])) b =
        ((e b : 𝓞 (AdjoinRoot (p : ℚ[X]))) : AdjoinRoot (p : ℚ[X])) :=
    fun b ↦ (algebraMap_factorEquivM19 p b).symm
  have hmem : ∀ (π : 𝓞 (AdjoinRoot (p : ℚ[X])))
      (b : modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) p),
      b ∈ Ideal.span {e.symm π} ↔ e b ∈ Ideal.span {π} := by
    intro π b
    rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨e c, by rw [hc, map_mul, RingEquiv.apply_symm_apply]⟩
    · rintro ⟨c, hc⟩
      exact ⟨e.symm c, by rw [← e.symm_apply_apply b, hc, map_mul]⟩
  have hspan : ∀ π : 𝓞 (AdjoinRoot (p : ℚ[X])),
      (Ideal.span {π}).map e.symm = Ideal.span {e.symm π} := fun π ↦ by
    rw [Ideal.map_span, Set.image_singleton]
  have hN₁ := norm_int_generator_add_three hmin hgen
  have hN₂ := norm_int_four_mul_generator_add_three hmin hgen
  have hprime : ∀ π : 𝓞 (AdjoinRoot (p : ℚ[X])), Algebra.norm ℤ π = 19 →
      (Ideal.span {e.symm π} :
        Ideal (modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)).IsPrime := by
    intro π hπ
    rw [← hspan]
    have := (isMaximal_span_of_norm_eq hπ).isPrime
    exact Ideal.map_isPrime_of_equiv _
  have hbot : ∀ π : 𝓞 (AdjoinRoot (p : ℚ[X])), Algebra.norm ℤ π = 19 →
      (Ideal.span {e.symm π} : Ideal (modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)) ≠ ⊥ := by
    intro π hπ
    rw [Ne, Ideal.span_singleton_eq_bot]
    intro h
    have h0 : π = 0 := by simpa using congrArg e h
    rw [h0, Algebra.norm_zero] at hπ
    exact absurd hπ (by norm_num)
  let w₁ : HeightOneSpectrum (modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :=
    ⟨Ideal.span {e.symm (θ + 3)}, hprime _ hN₁, hbot _ hN₁⟩
  let w₂ : HeightOneSpectrum (modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :=
    ⟨Ideal.span {e.symm (4 * θ + 3)}, hprime _ hN₂, hbot _ hN₂⟩
  have h₂₁ : e.symm (4 * θ + 3) ∉ w₁.asIdeal := by
    change e.symm (4 * θ + 3) ∉ Ideal.span {e.symm (θ + 3)}
    rw [hmem, RingEquiv.apply_symm_apply]
    exact four_mul_generator_add_three_notMem hmin hgen
  have h₁₂ : e.symm (θ + 3) ∉ w₂.asIdeal := by
    change e.symm (θ + 3) ∉ Ideal.span {e.symm (4 * θ + 3)}
    rw [hmem, RingEquiv.apply_symm_apply]
    exact generator_add_three_notMem hmin hgen
  have hw : w = w₁ ∨ w = w₂ := by
    have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
    have h19 : (19 : 𝓞 (AdjoinRoot (p : ℚ[X]))) ∈ w.asIdeal.map e := by
      have h := Ideal.mem_map_of_mem e h19w
      rwa [map_ofNat] at h
    rcases eq_of_nineteen_mem hmin hgen hP h19 with h | h
    · left
      ext1
      calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
        _ = Ideal.span {e.symm (θ + 3)} := by rw [h, hspan]
    · right
      ext1
      calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
        _ = Ideal.span {e.symm (4 * θ + 3)} := by rw [h, hspan]
  have hval19 : padicValRat 19 (19 : ℚ) = 1 := by
    have h := padicValRat.self (p := 19) (by norm_num)
    simpa using h
  -- the norm: `v₁₉(N u) = v_𝔭(u) + v_𝔮(u)`
  have hNorm := additive_eq_of_two_primes (L := AdjoinRoot (p : ℚ[X])) w₁ w₂ rfl rfl h₂₁ h₁₂
    (ν := fun x ↦ padicValRat 19 (Algebra.norm ℚ x)) (c₁ := 1) (c₂ := 1)
    (fun x y hx hy ↦ by
      simp only [map_mul]
      exact padicValRat.mul (Algebra.norm_ne_zero_iff.mpr hx) (Algebra.norm_ne_zero_iff.mpr hy))
    (by
      rw [he, RingEquiv.apply_symm_apply, coe_add_three, norm_generator_add_three hmin hgen,
        hval19])
    (by
      rw [he, RingEquiv.apply_symm_apply, coe_four_mul_add_three,
        norm_four_mul_generator_add_three hmin hgen, hval19])
    (fun a ha₁ ha₂ ↦ by
      rw [he, ← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]
      exact padicValInt.eq_zero_of_not_dvd (not_dvd_norm_of_notMem_nineteen hmin hgen
        (fun h ↦ ha₁ ((hmem _ a).mpr h)) (fun h ↦ ha₂ ((hmem _ a).mpr h))))
    u
  -- the embedding: `v₁₉(ev u) = v_𝔮(u)`
  have hEv := additive_eq_of_two_primes (L := AdjoinRoot (p : ℚ[X])) w₁ w₂ rfl rfl h₂₁ h₁₂
    (ν := fun x ↦ Padic.valuation (ev p x)) (c₁ := 0) (c₂ := 1)
    (fun x y hx hy ↦ by
      simp only [map_mul]
      exact Padic.valuation_mul ((map_ne_zero (ev p)).mpr hx) ((map_ne_zero (ev p)).mpr hy))
    (by
      rw [he, RingEquiv.apply_symm_apply, coe_add_three, map_add, hevθ, map_ofNat]
      exact valuation_thetaQ_add_three)
    (by
      rw [he, RingEquiv.apply_symm_apply, coe_four_mul_add_three, map_add, map_mul, hevθ,
        map_ofNat, map_ofNat]
      exact valuation_four_mul_thetaQ_add_three)
    (fun a _ ha₂ ↦ by
      rw [he]
      exact valuation_ev_eq_zero_of_notMem p hmin hgen hevθ (fun h ↦ ha₂ ((hmem _ a).mpr h)))
    u
  have hNsq : Even (padicValRat 19 (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) := by
    obtain ⟨q, hq⟩ := hN
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact (Algebra.norm_ne_zero_iff.mpr u.ne_zero) (by rw [hq, mul_zero])
    rw [hq, padicValRat.mul hq0 hq0]
    exact ⟨_, rfl⟩
  rw [hNorm] at hNsq
  rw [hEv] at hE
  obtain ⟨a, ha⟩ := hNsq
  obtain ⟨b, hb⟩ := hE
  rcases hw with rfl | rfl
  · exact ⟨b - a, by linarith⟩
  · exact ⟨-b, by linarith⟩

/-! ### 7. The local condition at `ℚ₁₉` -/

section Local19

attribute [local instance 10000] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- **The local claim, on coordinates.** For `(x, y) ∈ M19(ℚ₁₉)` with `x ≠ e`, the 19-adic
valuation of `x − e` is even. Write `f = (X − e) h` with `h ≡ (X − 9)² (mod 19)`. If `v(x) < 0`
then `v(y²) = 3 v(x)`, so `v(x)` is even and `v(x − e) = v(x)`; if `x` is integral and
`x ≢ e`, `x − e` is a unit; if `x ≡ e`, `h(x) ≡ f'(e) ≢ 0` is a unit and `v(x − e) = 2 v(y)`. -/
theorem even_valuation_sub_eZ {x y : ℚ_[19]}
    (hxy : y ^ 2 = x ^ 3 - 2 * x ^ 2 - 36 * x + 118) (hx : x ≠ (eZ : ℚ_[19])) :
    Even (Padic.valuation (x - (eZ : ℚ_[19]))) := by
  set e : ℚ_[19] := (eZ : ℚ_[19]) with he_def
  have hfact : y ^ 2 = (x - e) * (x ^ 2 + (e - 2) * x + (e ^ 2 - 2 * e - 36)) := by
    rw [hxy]
    linear_combination coe_eZ_eq
  have hxe0 : x - e ≠ 0 := sub_ne_zero.mpr hx
  have he1 : ‖e‖ ≤ 1 := PadicInt.norm_le_one eZ
  have he2 : ‖e - 2‖ ≤ 1 := by
    have h := PadicInt.norm_le_one (eZ - 2)
    rw [PadicInt.norm_def] at h
    convert h using 2
    simp only [PadicInt.coe_sub]
    rfl
  have hc : ‖e ^ 2 - 2 * e - 36‖ ≤ 1 := by
    have h := PadicInt.norm_le_one (eZ ^ 2 - 2 * eZ - 36)
    rw [PadicInt.norm_def] at h
    convert h using 2
    simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow]
    rfl
  by_cases hxn : ‖x‖ ≤ 1
  · let xZ : ℤ_[19] := ⟨x, hxn⟩
    have hxZ : (xZ : ℚ_[19]) = x := rfl
    by_cases hres : PadicInt.toZMod xZ = 3
    · -- `x ≡ e`: `h(x)` is a unit
      set hZ : ℤ_[19] := xZ ^ 2 + (eZ - 2) * xZ + (eZ ^ 2 - 2 * eZ - 36) with hhZ
      have hZres : PadicInt.toZMod hZ ≠ 0 := by
        rw [hhZ]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hres, toZMod_eZ]
        decide
      have hZv := valuation_coe_eq_zero_of_toZMod_ne_zero hZres
      have hZcoe : (hZ : ℚ_[19]) = x ^ 2 + (e - 2) * x + (e ^ 2 - 2 * e - 36) := by
        rw [hhZ]
        simp only [PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, hxZ]
        rfl
      have hZ0 : (hZ : ℚ_[19]) ≠ 0 := by
        have hn := (toZMod_ne_zero_iff_norm_eq_one hZ).mp hZres
        intro h0
        rw [PadicInt.norm_def, h0, norm_zero] at hn
        norm_num at hn
      rw [← hZcoe] at hfact
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [zero_pow two_ne_zero] at hfact
        exact mul_ne_zero hxe0 hZ0 hfact.symm
      have hv := congrArg Padic.valuation hfact
      rw [Padic.valuation_pow, Padic.valuation_mul hxe0 hZ0, hZv, add_zero] at hv
      exact ⟨Padic.valuation y, by rw [← hv]; push_cast; ring⟩
    · -- `x ≢ e`: `x − e` is a unit
      have hres' : PadicInt.toZMod (xZ - eZ) ≠ 0 := by
        rw [map_sub, toZMod_eZ, sub_ne_zero]
        exact hres
      have h := valuation_coe_eq_zero_of_toZMod_ne_zero hres'
      rw [PadicInt.coe_sub, hxZ] at h
      rw [h]
      exact ⟨0, by norm_num⟩
  · -- `v(x) < 0`
    have hx1 : 1 < ‖x‖ := not_le.mp hxn
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hx1
      norm_num at hx1
    have hn1 : ‖x - e‖ = ‖x‖ := by
      rw [sub_eq_add_neg, Padic.add_eq_max_of_ne (by rw [norm_neg]; linarith), norm_neg,
        max_eq_left (by linarith)]
    have hlin : ‖(e - 2) * x + (e ^ 2 - 2 * e - 36)‖ ≤ ‖x‖ := by
      refine (Padic.nonarchimedean _ _).trans (max_le ?_ (by linarith))
      rw [norm_mul]
      calc ‖e - 2‖ * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right he2 (norm_nonneg _)
        _ = ‖x‖ := one_mul _
    have hxx : ‖x‖ < ‖x ^ 2‖ := by
      rw [norm_pow]
      nlinarith
    have hn2 : ‖x ^ 2 + (e - 2) * x + (e ^ 2 - 2 * e - 36)‖ = ‖x‖ ^ 2 := by
      rw [add_assoc, Padic.add_eq_max_of_ne (by linarith), max_eq_left (by linarith), norm_pow]
    have hy : ‖y ^ 2‖ = ‖x ^ 3‖ := by
      rw [hfact, norm_mul, hn1, hn2, norm_pow]
      ring
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, norm_zero, norm_pow] at hy
      have : 0 < ‖x‖ ^ 3 := by positivity
      linarith
    have hv := valuation_eq_of_norm_eq (pow_ne_zero 2 hy0) (pow_ne_zero 3 hx0) hy
    rw [Padic.valuation_pow, Padic.valuation_pow] at hv
    have hv1 := valuation_eq_of_norm_eq hxe0 hx0 hn1
    rw [hv1]
    exact ⟨Padic.valuation y - Padic.valuation x, by push_cast at hv; linarith⟩

/-- The place `19` of `ℚ`. -/
noncomputable def placeNineteen : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨19, by norm_num⟩

/-- The `ℚ`-algebra equivalence `placeNineteen.adicCompletion ℚ ≃ₐ[ℚ] ℚ_[19]`. -/
noncomputable def completionNineteenEquiv :
    placeNineteen.adicCompletion ℚ ≃ₐ[ℚ] ℚ_[19] :=
  (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨19, by norm_num⟩).symm.toAlgEquiv

theorem eval_f_baseChange19 (x : ℚ_[19]) :
    (modelM19.baseChange ℚ_[19]).toAffine.f.eval x = x ^ 3 - 2 * x ^ 2 - 36 * x + 118 := by
  rw [baseChange_f, f_modelM19]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  simp only [map_neg, map_ofNat]
  ring

/-- Evaluation of `(modelM19 ⁄ ℚ₁₉).A` at `e`, composed with `completionNineteenEquiv`. -/
noncomputable def evE :
    (modelM19.baseChange (placeNineteen.adicCompletion ℚ)).toAffine.A →+* ℚ_[19] :=
  AdjoinRoot.lift completionNineteenEquiv.toRingHom (eZ : ℚ_[19]) (by
    have hmap : (modelM19.baseChange (placeNineteen.adicCompletion ℚ)).toAffine.f.map
        completionNineteenEquiv.toRingHom =
        (modelM19.baseChange ℚ_[19]).toAffine.f := by
      rw [baseChange_f, baseChange_f, Polynomial.map_map]
      congr 1
      exact RingHom.ext_rat _ _
    rw [← Polynomial.eval_map, hmap, eval_f_baseChange19]
    exact coe_eZ_eq)

theorem evE_comp_mapA (p : modelM19.toAffine.f.Factors) :
    evE.comp (modelM19.toAffine.mapA (placeNineteen.adicCompletion ℚ)) =
      (ev p).comp (AdjoinRoot.projFactor modelM19.toAffine.f_ne_zero
        modelM19.toAffine.squarefree_f p).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · exact RingHom.ext_rat _ _
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have h1 : modelM19.toAffine.mapA (placeNineteen.adicCompletion ℚ)
        (AdjoinRoot.root modelM19.toAffine.f) =
        AdjoinRoot.root (modelM19.baseChange (placeNineteen.adicCompletion ℚ)).toAffine.f := by
      rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]
    have h2 : AdjoinRoot.projFactor modelM19.toAffine.f_ne_zero modelM19.toAffine.squarefree_f p
        (AdjoinRoot.root modelM19.toAffine.f) = AdjoinRoot.root (p : ℚ[X]) := by
      rw [← AdjoinRoot.mk_X, AdjoinRoot.projFactor_mk, AdjoinRoot.mk_X]
    rw [h1, h2, evE, AdjoinRoot.lift_root, ev_root]

open scoped Classical in
/-- **The local claim at 19**: for every class in the local image at `ℚ₁₉`, the `ℚ₁₉`-component
`ev` of the Kummer image has even valuation (`c₁₉ = 3` is odd: the local image is unramified). -/
theorem even_valuation_ev_of_localCondition (p : modelM19.toAffine.f.Factors)
    {u : modelM19.toAffine.Aˣ}
    (hu : (QuotientGroup.mk u : modelM19.toAffine.M) ∈
      modelM19.toAffine.localCondition (placeNineteen.adicCompletion ℚ)) :
    Even (Padic.valuation (ev p (AdjoinRoot.projFactor modelM19.toAffine.f_ne_zero
      modelM19.toAffine.squarefree_f p (u : modelM19.toAffine.A)))) := by
  let L := placeNineteen.adicCompletion ℚ
  let E := completionNineteenEquiv
  have hev : ev p (AdjoinRoot.projFactor modelM19.toAffine.f_ne_zero
      modelM19.toAffine.squarefree_f p (u : modelM19.toAffine.A)) =
      evE (modelM19.toAffine.mapA L (u : modelM19.toAffine.A)) :=
    (RingHom.congr_fun (evE_comp_mapA p) (u : modelM19.toAffine.A)).symm
  rw [hev]
  rw [mem_localCondition_iff, localRes_mk] at hu
  obtain ⟨P, hP⟩ := hu
  have hP' : (modelM19.baseChange L).toAffine.μ₀ (Multiplicative.toAdd P) =
      (QuotientGroup.mk (Units.map (modelM19.toAffine.mapA L).toMonoidHom u) :
        (modelM19.baseChange L).toAffine.M) := by
    rw [← μ_apply]
    exact hP
  have even_of_eq : ∀ {a : (modelM19.baseChange L).toAffine.Aˣ},
      (QuotientGroup.mk a : (modelM19.baseChange L).toAffine.M) =
        (QuotientGroup.mk (Units.map (modelM19.toAffine.mapA L).toMonoidHom u) :
          (modelM19.baseChange L).toAffine.M) →
      Even (Padic.valuation (evE (a : (modelM19.baseChange L).toAffine.A))) →
      Even (Padic.valuation (evE (modelM19.toAffine.mapA L (u : modelM19.toAffine.A)))) := by
    intro a ha hs
    obtain ⟨z, hz⟩ := QuotientGroup.eq.mp ha
    have hu_eq : Units.map (modelM19.toAffine.mapA L).toMonoidHom u = a * z ^ 2 := by
      have hz' : z ^ 2 = a⁻¹ * Units.map (modelM19.toAffine.mapA L).toMonoidHom u := hz
      rw [hz', mul_inv_cancel_left]
    have hv := congrArg (fun x : _ˣ => evE (x : (modelM19.baseChange L).toAffine.A)) hu_eq
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_mul,
      Units.val_pow_eq_pow_val, map_mul, map_pow] at hv
    have ha0 : evE (a : (modelM19.baseChange L).toAffine.A) ≠ 0 := (a.isUnit.map evE).ne_zero
    have hz0 : evE (z : (modelM19.baseChange L).toAffine.A) ≠ 0 := (z.isUnit.map evE).ne_zero
    rw [hv, Padic.valuation_mul ha0 (pow_ne_zero 2 hz0), Padic.valuation_pow]
    obtain ⟨k, hk⟩ := hs
    exact ⟨k + Padic.valuation (evE (z : (modelM19.baseChange L).toAffine.A)), by
      rw [hk]; push_cast; ring⟩
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt, ← Point.zero_def, μ₀_zero] at hP'
    refine even_of_eq hP' ⟨0, ?_⟩
    rw [Units.val_one, map_one, Padic.valuation_one]
    norm_num
  · rw [hPt, μ₀_some] at hP'
    set x' : ℚ_[19] := E x
    set y' : ℚ_[19] := E y
    have hevalf : E ((modelM19.baseChange L).toAffine.f.eval x) =
        x' ^ 3 - 2 * x' ^ 2 - 36 * x' + 118 := by
      rw [baseChange_f, f_modelM19]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C, map_add, map_mul, map_pow]
      rw [E.commutes, E.commutes, E.commutes]
      simp only [map_neg, map_ofNat]
      ring
    have heq' : y' ^ 2 = x' ^ 3 - 2 * x' ^ 2 - 36 * x' + 118 := by
      have heqL := (equation_iff_eval_f_eq_sq _ x y).mp hxy.1
      have h1 := congrArg E heqL
      rw [hevalf, map_pow] at h1
      exact h1.symm
    have hev_mk : ∀ q : L[X],
        evE (AdjoinRoot.mk (modelM19.baseChange L).toAffine.f q) =
          (q.map E.toRingHom).eval (eZ : ℚ_[19]) := fun q => by
      rw [evE, AdjoinRoot.lift_mk, Polynomial.eval_map]
    have hC : evE (AdjoinRoot.mk (modelM19.baseChange L).toAffine.f (C x)) = x' := by
      rw [hev_mk, Polynomial.map_C, Polynomial.eval_C]
      rfl
    have hX : evE (AdjoinRoot.mk (modelM19.baseChange L).toAffine.f X) = (eZ : ℚ_[19]) := by
      rw [hev_mk, Polynomial.map_X, Polynomial.eval_X]
    by_cases hfx : (modelM19.baseChange L).toAffine.f.eval x = 0
    · rw [μX_of_eval_f_eq_zero hfx] at hP'
      refine even_of_eq hP' ?_
      have hfx' : x' ^ 3 - 2 * x' ^ 2 - 36 * x' + 118 = 0 := by
        rw [← hevalf, hfx, map_zero]
      have hfc : evE (AdjoinRoot.mk (modelM19.baseChange L).toAffine.f
            ((modelM19.baseChange L).toAffine.fCofactor x)) =
          (eZ : ℚ_[19]) ^ 2 + (x' + -2) * (eZ : ℚ_[19]) + (x' ^ 2 + -2 * x' + -36) := by
        rw [hev_mk]
        simp only [Affine.fCofactor, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C,
          map_add, map_mul, map_pow]
        have ha2 : E.toRingHom (modelM19.baseChange L).toAffine.a₂ = -2 := by
          change E (algebraMap ℚ L (-2)) = -2
          rw [E.commutes]
          norm_num
        have ha4 : E.toRingHom (modelM19.baseChange L).toAffine.a₄ = -36 := by
          change E (algebraMap ℚ L (-36)) = -36
          rw [E.commutes]
          norm_num
        have hx : E.toRingHom x = x' := rfl
        rw [ha2, ha4, hx]
      rw [IsUnit.unit_spec, map_add, map_sub, map_add evE, map_sub evE, hC, hX, hfc]
      by_cases hxe : x' = (eZ : ℚ_[19])
      · -- `x = e`: the value is `f'(e) ≡ −21 ≢ 0`
        rw [hxe]
        have hd : PadicInt.toZMod (3 * eZ ^ 2 - 4 * eZ - 36) ≠ 0 := by
          simp only [map_sub, map_mul, map_pow, map_ofNat, toZMod_eZ]
          decide
        have h := valuation_coe_eq_zero_of_toZMod_ne_zero hd
        have hcoe : ((3 * eZ ^ 2 - 4 * eZ - 36 : ℤ_[19]) : ℚ_[19]) =
            3 * (eZ : ℚ_[19]) ^ 2 - 4 * (eZ : ℚ_[19]) - 36 := by
          simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow]
          rfl
        rw [hcoe] at h
        rw [show (eZ : ℚ_[19]) - (eZ : ℚ_[19]) + ((eZ : ℚ_[19]) ^ 2 +
            ((eZ : ℚ_[19]) + -2) * (eZ : ℚ_[19]) + ((eZ : ℚ_[19]) ^ 2 + -2 * (eZ : ℚ_[19]) + -36)) =
            3 * (eZ : ℚ_[19]) ^ 2 - 4 * (eZ : ℚ_[19]) - 36 by ring, h]
        exact ⟨0, by norm_num⟩
      · -- another root: the cofactor vanishes and the value is `x − e`
        have hh : x' ^ 2 + ((eZ : ℚ_[19]) - 2) * x' +
            ((eZ : ℚ_[19]) ^ 2 - 2 * (eZ : ℚ_[19]) - 36) = 0 := by
          have hprod : (x' - (eZ : ℚ_[19])) * (x' ^ 2 + ((eZ : ℚ_[19]) - 2) * x' +
              ((eZ : ℚ_[19]) ^ 2 - 2 * (eZ : ℚ_[19]) - 36)) = 0 := by
            linear_combination hfx' - coe_eZ_eq
          exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hxe)
        have h := even_valuation_sub_eZ heq' hxe
        convert h using 2
        linear_combination hh
    · rw [μX_of_eval_f_ne_zero hfx] at hP'
      refine even_of_eq hP' ?_
      rw [IsUnit.unit_spec, map_sub, map_sub evE, hC, hX]
      have hxe : x' ≠ (eZ : ℚ_[19]) := by
        intro h
        apply hfx
        apply E.injective
        rw [hevalf, map_zero, h]
        exact coe_eZ_eq
      exact even_valuation_sub_eZ heq' hxe

end Local19

/-! ### 8. `Sel₂ ≤ A(∅, 2)`, `#Sel₂ = 2`, and `Ш(M19)[2] = 0` -/

/-- The norm condition, componentwise, in the single field factor. -/
theorem isSquare_norm_projFactor_modelM19 (u : modelM19.toAffine.Aˣ)
    (hN : modelM19.toAffine.normM (u : modelM19.toAffine.M) = 1)
    (p : modelM19.toAffine.f.Factors) :
    IsSquare (Algebra.norm ℚ (AdjoinRoot.projFactor modelM19.toAffine.f_ne_zero
      modelM19.toAffine.squarefree_f p (u : modelM19.toAffine.A))) := by
  obtain rfl : p = default := Subsingleton.elim _ _
  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hN
  obtain ⟨z, hz⟩ := hN
  have h := AdjoinRoot.norm_eq_prod_norm_projFactor modelM19.toAffine.f_ne_zero
    modelM19.toAffine.squarefree_f (u : modelM19.toAffine.A)
  rw [Fintype.prod_unique] at h
  refine ⟨z, h.symm.trans ?_⟩
  rw [← sq]
  simpa using hz.symm

open scoped Classical in
/-- **Every 2-Selmer class of `modelM19` lies in `A(∅, 2)`**: TauCeti's bound outside `{2, 19}`,
the norm at the prime above 2, and the norm with the local condition at `ℚ₁₉` at the two primes
above 19. -/
theorem selmerGroup₂_modelM19_le_selmerGroupA_empty {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    modelM19.toAffine.selmerGroup₂ (𝓞 ℚ) Loc ≤
      modelM19.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  intro m hm
  have hS := selmerGroup₂_modelM19_le_selmerGroupA Loc hm
  have hm' := (modelM19.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
  have hloc := hm'.2.1 placeNineteen
  rw [mem_selmerGroupA_iff] at hS ⊢
  intro p
  have hSp := hS p
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff] at hSp ⊢
  intro w _
  have hN := isSquare_norm_projFactor_modelM19 u hm'.1 p
  have hE := even_valuation_ev_of_localCondition p hloc
  by_cases hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ)
      (modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) placesTwoNineteen
  · have h : (2 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal ∨
        (19 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal := hw
    simp only [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h
    rcases h with h2 | h19
    · exact two_dvd_of_two_mem p w h2 _ (by simpa using hN)
    · exact two_dvd_of_nineteen_mem p w h19 _ (by simpa using hN) (by simpa using hE)
  · exact hSp w hw

/-- **`#A(∅, 2) = 4`**: the field factor has unit rank 1 and class number 1 (`Cubic76`). -/
theorem card_selmerGroupA_empty_modelM19 :
    Nat.card (modelM19.toAffine.selmerGroupA (𝓞 ℚ) ∅) = 4 := by
  obtain ⟨θ, hmin, hgen, -⟩ :=
    exists_generator_modelM19 (default : modelM19.toAffine.f.Factors)
  have hu :
      finrank ℤ (Additive (modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)ˣ) = 1 :=
    (finrank_units_integralClosure ℚ _).trans (Cubic76.units_rank_eq_one hmin hgen)
  have hpid : IsPrincipalIdealRing (modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) :=
    (isPrincipalIdealRing_integralClosure_iff ℚ _).mpr (Cubic76.classNumber_eq_one hmin hgen)
  have hc :
      Nat.card (ClassGroup (modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)) = 1 := by
    rw [Nat.card_eq_fintype_card, card_classGroup_eq_one]
  have hk : Nat.card (powMonoidHom 2 :
      ClassGroup (modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker = 1 := by
    have h1 := (Subgroup.card_le_card_group (powMonoidHom 2 :
      ClassGroup (modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker).trans hc.le
    have h2 : 0 < Nat.card (powMonoidHom 2 :
      ClassGroup (modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (modelM19.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker :=
      Nat.card_pos
    omega
  rw [card_selmerGroupA, Fintype.prod_unique, card_selmerGroupFactor_empty, hu, hk]
  norm_num

open scoped Classical in
/-- **`#Sel₂(modelM19/ℚ) ≤ 2`**, for every auxiliary family `Loc`: the 2-Selmer group lies in the
kernel of the norm on `A(∅, 2)`, which has order 4 and on which the norm class of `−1` is
non-trivial. -/
theorem card_selmerGroup₂_modelM19_le_two {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    Nat.card (modelM19.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) ≤ 2 := by
  have hA := card_selmerGroupA_empty_modelM19
  have : Finite (modelM19.toAffine.selmerGroupA (𝓞 ℚ) ∅) :=
    Nat.finite_of_card_ne_zero (by rw [hA]; norm_num)
  set φ := modelM19.toAffine.normM.domRestrict (modelM19.toAffine.selmerGroupA (𝓞 ℚ) ∅)
  have hker : Nat.card (modelM19.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) ≤ Nat.card φ.ker :=
    Nat.card_le_card_of_injective
      (fun m ↦ ⟨⟨m, selmerGroup₂_modelM19_le_selmerGroupA_empty Loc m.property⟩,
        ((modelM19.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp m.property).1⟩)
      fun m m' hm ↦ Subtype.ext (congrArg (fun x : φ.ker ↦
        ((x : modelM19.toAffine.selmerGroupA (𝓞 ℚ) ∅) : modelM19.toAffine.M)) hm)
  have hne : φ ⟨_, modelM19.toAffine.neg_one_mem_selmerGroupA (𝓞 ℚ) ∅⟩ ≠ 1 := by
    rw [MonoidHom.domRestrict_apply, normM_neg_one, Ne,
      TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    rintro ⟨z, hz⟩
    have hz' : z ^ 2 = -1 := by simpa using hz
    nlinarith [sq_nonneg z]
  have : Finite φ.range := Finite.of_surjective _ φ.rangeRestrict_surjective
  have hrange : 2 ≤ Nat.card φ.range :=
    Finite.one_lt_card_iff_nontrivial.mpr
      ⟨⟨1, ⟨_, _, rfl⟩, fun h1 ↦ hne (congrArg Subtype.val h1).symm⟩⟩
  have hmul := Subgroup.card_ker_mul_card_range φ
  rw [hA] at hmul
  have hk : Nat.card φ.ker ≤ 2 := by nlinarith
  exact hker.trans hk

private theorem finrank_point_modelM19_default : finrank ℤ modelM19.toAffine.Point = 1 := by
  have h := TauTrack.TwistFamily.finrank_point_twist19_eq_one
  rw [baseChange_M19] at h
  exact h

/-- **The rank of `modelM19` over `ℚ` is 1**, whichever decidable equality the group law uses. -/
theorem finrank_point_modelM19 [DecidableEq ℚ] : finrank ℤ modelM19.toAffine.Point = 1 := by
  convert finrank_point_modelM19_default

section RankClassical

noncomputable local instance (priority := high) : DecidableEq ℚ :=
  fun a b => Classical.propDecidable (a = b)

private theorem finrank_point_modelM19_cl : finrank ℤ modelM19.toAffine.Point = 1 :=
  finrank_point_modelM19

private theorem card_ker_nsmul_two_modelM19_cl :
    Nat.card (nsmulAddMonoidHom (α := modelM19.toAffine.Point) 2).ker = 1 := by
  have hfg : AddGroup.FG modelM19.toAffine.Point :=
    fg_point_of_numberField (W := modelM19.toAffine)
  have : Finite (modelM19.toAffine.selmerGroup₂ (𝓞 ℚ) (fun _ : Unit => ℝ)) :=
    modelM19.toAffine.finite_selmerGroup₂ _
  have hle : Nat.card (μ (W := modelM19.toAffine)).range ≤ 2 :=
    (Subgroup.card_le_of_le
      (modelM19.toAffine.range_μ_le_selmerGroup₂ (𝓞 ℚ) (fun _ : Unit => ℝ))).trans
      (card_selmerGroup₂_modelM19_le_two (fun _ : Unit => ℝ))
  have hfin_rng : Finite (μ (W := modelM19.toAffine)).range :=
    Finite.of_injective _ (Subgroup.inclusion_injective
      (modelM19.toAffine.range_μ_le_selmerGroup₂ (𝓞 ℚ) (fun _ : Unit => ℝ)))
  have hpos : 0 < Nat.card (μ (W := modelM19.toAffine)).range := Nat.card_pos
  rw [modelM19.toAffine.card_range_μ, finrank_point_modelM19, pow_one] at hle hpos
  omega

end RankClassical

/-- **`modelM19(ℚ)[2] = 0`**: `f` has no rational root. -/
theorem card_ker_nsmul_two_modelM19 [inst : DecidableEq ℚ] :
    Nat.card (nsmulAddMonoidHom (α := modelM19.toAffine.Point) 2).ker = 1 := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact card_ker_nsmul_two_modelM19_cl

open scoped Classical in
/-- **`#Sel₂(modelM19/ℚ) = 2`**, for every auxiliary family `Loc`. -/
theorem card_selmerGroup₂_modelM19_eq_two {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    Nat.card (modelM19.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) = 2 := by
  have hle := card_selmerGroup₂_modelM19_le_two Loc
  have hge := modelM19.toAffine.pow_rank_le_card_selmerGroup₂ Loc
  rw [finrank_point_modelM19_cl, card_ker_nsmul_two_modelM19_cl] at hge
  omega

open scoped Classical in
private theorem card_selmerGroup₂_of_eq {W : WeierstrassCurve ℚ} (h : W = modelM19)
    [W.IsElliptic] [W.toAffine.IsCharNeTwoNF] {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    Nat.card (W.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) = 2 := by
  subst h
  exact card_selmerGroup₂_modelM19_eq_two Loc

open scoped Classical in
/-- **`#Sel₂(M19/ℚ) = 2`**, for every auxiliary family `Loc`. -/
theorem card_selmerGroup₂_M19_eq_two {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    Nat.card ((M19⁄ℚ).toAffine.selmerGroup₂ (𝓞 ℚ) Loc) = 2 :=
  card_selmerGroup₂_of_eq baseChange_M19 Loc

open scoped Classical in
/-- **`#Sel₂(M19/ℚ) ≤ 2 = 2^rank · #M19(ℚ)[2]`**, for every auxiliary family `Loc`. -/
theorem card_selmerGroup₂_M19_le_two {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    Nat.card ((M19⁄ℚ).toAffine.selmerGroup₂ (𝓞 ℚ) Loc) ≤ 2 :=
  (card_selmerGroup₂_M19_eq_two Loc).le

/-- **`Ш(modelM19)[2] = 0`**. -/
theorem sha_torsionBy_two_modelM19 : AddSubgroup.torsionBy modelM19.sha 2 = ⊥ := by
  refine TauTrack.S51.ShaTwo.sha_torsionBy_two_eq_bot _ (isUnit_iff_ne_zero.2 (by norm_num)) ?_
  rw [card_selmerGroup₂_modelM19_eq_two, finrank_point_modelM19, card_ker_nsmul_two_modelM19]
  norm_num

/-- **`Ш(M19/ℚ)[2] = 0`** for `M19 : y² = x³ − 2x² − 36x + 118`, the twist of `19a1` by `−8`. -/
theorem sha_torsionBy_two_M19 : AddSubgroup.torsionBy (M19⁄ℚ).sha 2 = ⊥ := by
  rw [baseChange_M19]
  exact sha_torsionBy_two_modelM19

/-- **`Ш(M19/ℚ)[p] = 0` for every prime `p ≠ 3`**: `p = 2` here, `p ≥ 5` by `sha_twist19_eq_bot`. -/
theorem sha_torsionBy_prime_M19 {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) :
    AddSubgroup.torsionBy (M19⁄ℚ).sha p = ⊥ := by
  by_cases hp2 : p = 2
  · subst hp2
    exact sha_torsionBy_two_M19
  · exact TauTrack.TwistFamily.sha_twist19_eq_bot hp2 hp3

end TauTrack.TwistFamily.ShaTwo19
