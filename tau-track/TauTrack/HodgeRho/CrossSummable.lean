module

public import TauTrack.HodgeRho.CrossTerm
public import TauTrack.Hub.RHPencil
public import TauTrack.S69.PsiLSeries

/-!
# The cross term converges on `Re s > 2` and does not vanish there

`CrossTerm.lean` built `crossFun`, the Euler product whose Bell series at `p ≥ 5` is
`det(1 − X·Frob_p | H¹(E_i) ⊗ H¹(E_ρ))⁻¹`, and `h2MixedFun = id ⋆ id ⋆ crossFun`. Here the
Dirichlet series of both are shown to converge absolutely on `Re s > 2`, the identity
`L(H²(E_i × E_ρ), s) = ζ(s − 1)² L(H¹ ⊗ H¹, s)` is proved there, and the cross term is shown to
be nonzero on the whole half-plane.

## The bound: Hasse at both factors

* `exists_roots_of_sq_le`: from `a² ≤ 4q` (Hasse's bound, TauCeti's
  `frobeniusTrace_sq_le_four_mul_card`) the roots `α₁, α₂` of `X² − aX + q` have `|αⱼ|² = q`
  (`Hub.rh_genus_one_iff`).
* `exists_crossRoots`: **over `ℂ`, `det(1 − X·Frob_p) = ∏ (1 − rⱼX)` with four roots
  `rⱼ = αᵢβₖ` of absolute value `p`** (S67's `mixedTensorCharPoly_eq_prod`).
* `norm_coeff_mul_le`: **majorants multiply**: coefficientwise bounds of complex power series by
  real ones pass to products. With `|rⱼ| = p` each factor `Σ rⱼⁿXⁿ` is majorised by `Σ pⁿXⁿ`, the
  Bell series of `n ↦ n`, so `(Σ pⁿXⁿ)⁴`, the Bell series of `id ⋆ id ⋆ id ⋆ id`, majorises
  `crossFun` at `p`.
* `abs_crossFun_le`: **`|c(n)| ≤ (id ⋆ id ⋆ id ⋆ id)(n)`**, the coefficients of `ζ(s − 1)⁴`.

## The analytic statements

* `crossFunC_summable`: **`Σ c(n) n^{−s}` converges absolutely on `Re s > 2`**.
* `LSeries_h2MixedFun`: **`L(H²(E_i × E_ρ), s) = ζ(s − 1)² · Σ c(n) n^{−s}` on `Re s > 2`**, the
  analogue of `Zeta12.LSeries_h2FunRho`; `LSeries_h2MixedFun_eq_LH2Mixed` joins it to the
  continued function `LH2Mixed` of `CrossTerm.lean`.
* `crossInv`: **the Dirichlet inverse of `crossFun`**, the multiplicative function whose Bell series
  at `p ≥ 5` is the polynomial `det(1 − X·Frob_p)` itself (`crossFun_mul_crossInv`). Its
  coefficients are elementary symmetric functions of the `rⱼ`, majorised the same way
  (`abs_crossInv_le`).
* `LSeries_crossFunC_mul_crossInvC`, `LSeries_crossFunC_ne_zero`: **`L(H¹ ⊗ H¹, s) · L(c⁻¹, s) = 1`,
  so the cross term has no zero on `Re s > 2`**: the Euler product argument, with the inverse
  carrying the finite local polynomials.

What remains of the named input `ContinuesToTwo crossFunC` is the edge `Re s = 2` itself:
continuation to a neighbourhood of `s = 2`, and `L(2) ≠ 0` (`CrossEdge.lean`).
-/

@[expose] public section

open ArithmeticFunction PowerSeries

namespace TauTrack.HodgeRho

open TauTrack TauTrack.S54 TauTrack.S62 TauTrack.Zeta12

/-! ### Majorants -/

/-- **Majorants multiply**: coefficientwise bounds by real power series pass to products. -/
theorem norm_coeff_mul_le {A B : PowerSeries ℂ} {A' B' : PowerSeries ℝ}
    (hA : ∀ k, ‖coeff k A‖ ≤ coeff k A') (hB : ∀ k, ‖coeff k B‖ ≤ coeff k B') (k : ℕ) :
    ‖coeff k (A * B)‖ ≤ coeff k (A' * B') := by
  rw [coeff_mul, coeff_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul (hA _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hA _))

/-- The geometric majorant `Σ qⁿXⁿ`. -/
noncomputable def geomR (q : ℝ) : PowerSeries ℝ := mk fun n ↦ q ^ n

theorem norm_coeff_geom_le {r : ℂ} {q : ℝ} (h : ‖r‖ = q) (k : ℕ) :
    ‖coeff k (mk fun n ↦ r ^ n)‖ ≤ coeff k (geomR q) := by
  rw [geomR, coeff_mk, coeff_mk, norm_pow, h]

theorem norm_coeff_one_sub_le {r : ℂ} {q : ℝ} (h : ‖r‖ = q) (k : ℕ) :
    ‖coeff k (1 - C r * X)‖ ≤ coeff k (geomR q) := by
  have hq : 0 ≤ q := h ▸ norm_nonneg r
  rw [geomR, coeff_mk]
  rcases k with _ | _ | k
  · simp
  · simp [h]
  · simp
    positivity

/-- Four factors, each majorised by `Σ qⁿXⁿ`. -/
theorem norm_coeff_mul4_le {A₁ A₂ A₃ A₄ : PowerSeries ℂ} {q : ℝ}
    (h₁ : ∀ k, ‖coeff k A₁‖ ≤ coeff k (geomR q)) (h₂ : ∀ k, ‖coeff k A₂‖ ≤ coeff k (geomR q))
    (h₃ : ∀ k, ‖coeff k A₃‖ ≤ coeff k (geomR q)) (h₄ : ∀ k, ‖coeff k A₄‖ ≤ coeff k (geomR q))
    (k : ℕ) : ‖coeff k (A₁ * A₂ * A₃ * A₄)‖ ≤ coeff k (geomR q ^ 4) := by
  rw [pow_succ, pow_succ, pow_succ, pow_one]
  exact norm_coeff_mul_le (norm_coeff_mul_le (norm_coeff_mul_le h₁ h₂) h₃) h₄ k

/-- `Σ pⁿXⁿ` is the Bell series of `n ↦ n`. -/
theorem geomR_eq (p : ℕ) : geomR p = map (Int.castRingHom ℝ) (TauTrack.bell p idA) := by
  ext k
  simp [geomR, coeff_map]

/-- `(Σ pⁿXⁿ)⁴` is the Bell series of `id ⋆ id ⋆ id ⋆ id`. -/
theorem coeff_geomR_pow_four {p : ℕ} (hp : p.Prime) (k : ℕ) :
    coeff k (geomR p ^ 4) = (((idA * idA * idA * idA) (p ^ k) : ℤ) : ℝ) := by
  rw [geomR_eq, ← map_pow, coeff_map, pow_succ, pow_succ, pow_succ, pow_one, ← bell_mul hp,
    ← bell_mul hp, ← bell_mul hp, coeff_bell]
  rfl

theorem mul_apply_nonneg {f g : ArithmeticFunction ℤ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (n : ℕ) : 0 ≤ (f * g) n := by
  rw [ArithmeticFunction.mul_apply]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hf _) (hg _)

theorem idA4_nonneg (n : ℕ) : 0 ≤ (idA * idA * idA * idA) n := by
  have h1 : ∀ n, 0 ≤ idA n := fun n ↦ by simp
  exact mul_apply_nonneg (mul_apply_nonneg (mul_apply_nonneg h1 h1) h1) h1 n

theorem idA4_isMultiplicative : (idA * idA * idA * idA).IsMultiplicative :=
  ((idA_isMultiplicative.mul idA_isMultiplicative).mul idA_isMultiplicative).mul
    idA_isMultiplicative

/-! ### The roots -/

/-- **From `a² ≤ 4q`, the two roots of `X² − aX + q` lie on `|α|² = q`.** -/
theorem exists_roots_of_sq_le {a : ℤ} {q : ℕ} (h : a ^ 2 ≤ 4 * (q : ℤ)) :
    ∃ α₁ α₂ : ℂ, α₁ + α₂ = a ∧ α₁ * α₂ = q ∧ ‖α₁‖ ^ 2 = q ∧ ‖α₂‖ ^ 2 = q := by
  obtain ⟨γ, hγ⟩ : ∃ γ : ℂ, 1 * (γ * γ) + (-(a : ℂ)) * γ + (q : ℂ) = 0 :=
    exists_quadratic_eq_zero one_ne_zero (IsAlgClosed.isSquare _)
  have hrh := (Hub.rh_genus_one_iff (a := (a : ℝ)) (q := (q : ℝ))).mp (by exact_mod_cast h)
  refine ⟨γ, a - γ, by ring, by linear_combination -hγ, ?_, ?_⟩
  · rw [← Complex.normSq_eq_norm_sq]
    exact hrh γ (by push_cast; linear_combination hγ)
  · rw [← Complex.normSq_eq_norm_sq]
    exact hrh _ (by push_cast; linear_combination hγ)

theorem norm_mul_of_sq {α β : ℂ} {q : ℝ} (hq : 0 ≤ q) (hα : ‖α‖ ^ 2 = q) (hβ : ‖β‖ ^ 2 = q) :
    ‖α * β‖ = q := by
  rw [norm_mul]
  have h : (‖α‖ * ‖β‖) ^ 2 = q ^ 2 := by rw [mul_pow, hα, hβ, sq]
  exact (pow_left_inj₀ (by positivity) hq two_ne_zero).mp h

/-- **Hasse's bound for `E_i` mod `p`**: `a_p² ≤ 4p`. -/
theorem trace32_sq_le (p : ℕ) [Fact p.Prime] :
    (curve32 (ZMod p)).frobeniusTrace ^ 2 ≤ 4 * (p : ℤ) := by
  have h := (curve32 (ZMod p)).frobeniusTrace_sq_le_four_mul_card
  rwa [Nat.card_zmod] at h

/-- **Hasse's bound for `E_ρ` mod `p`**: `b_p² ≤ 4p`. -/
theorem trace27_sq_le (p : ℕ) [Fact p.Prime] :
    (curve27 (ZMod p)).frobeniusTrace ^ 2 ≤ 4 * (p : ℤ) := by
  have h := (curve27 (ZMod p)).frobeniusTrace_sq_le_four_mul_card
  rwa [Nat.card_zmod] at h

theorem map_mixedTensorCharPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a b d : R) :
    (mixedTensorCharPoly a b d).map f = mixedTensorCharPoly (f a) (f b) (f d) := by
  simp [mixedTensorCharPoly, map_ofNat]

/-- **Over `ℂ`, `det(1 − X·Frob_p | H¹(E_i) ⊗ H¹(E_ρ)) = ∏ (1 − rⱼX)` with `|rⱼ| = p`.** -/
theorem exists_crossRoots (p : ℕ) [Fact p.Prime] :
    ∃ r : Fin 4 → ℂ, (∀ j, ‖r j‖ = p) ∧
      map (Int.castRingHom ℂ) (crossPoly p : PowerSeries ℤ) =
        (1 - C (r 0) * X) * (1 - C (r 1) * X) * (1 - C (r 2) * X) * (1 - C (r 3) * X) := by
  obtain ⟨α₁, α₂, ha, hαp, hα₁, hα₂⟩ := exists_roots_of_sq_le (trace32_sq_le p)
  obtain ⟨β₁, β₂, hb, hβp, hβ₁, hβ₂⟩ := exists_roots_of_sq_le (trace27_sq_le p)
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  refine ⟨![α₁ * β₁, α₁ * β₂, α₂ * β₁, α₂ * β₂], fun j ↦ ?_, ?_⟩
  · fin_cases j
    · exact norm_mul_of_sq hp hα₁ hβ₁
    · exact norm_mul_of_sq hp hα₁ hβ₂
    · exact norm_mul_of_sq hp hα₂ hβ₁
    · exact norm_mul_of_sq hp hα₂ hβ₂
  · rw [← Polynomial.polynomial_map_coe, crossPoly, map_mixedTensorCharPoly]
    simp only [eq_intCast, Int.cast_natCast]
    rw [← ha, ← hb, ← hαp, mixedTensorCharPoly_eq_prod _ _ _ _ (hαp.trans hβp.symm)]
    simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_C,
      Polynomial.coe_X, Matrix.cons_val]

/-- The product of four geometric series inverts `∏ (1 − rⱼX)`. -/
theorem geom4_mul (r : Fin 4 → ℂ) :
    (mk fun n ↦ r 0 ^ n) * (mk fun n ↦ r 1 ^ n) * (mk fun n ↦ r 2 ^ n) * (mk fun n ↦ r 3 ^ n) *
      ((1 - C (r 0) * X) * (1 - C (r 1) * X) * (1 - C (r 2) * X) * (1 - C (r 3) * X)) = 1 := by
  calc _ = ((mk fun n ↦ r 0 ^ n) * (1 - C (r 0) * X)) * ((mk fun n ↦ r 1 ^ n) * (1 - C (r 1) * X)) *
        ((mk fun n ↦ r 2 ^ n) * (1 - C (r 2) * X)) * ((mk fun n ↦ r 3 ^ n) * (1 - C (r 3) * X)) :=
        by ring
    _ = 1 := by simp only [S69.PsiLSeries.mk_pow_mul_one_sub, mul_one]

/-! ### The coefficient bound -/

/-- **At `p ≥ 5`: `|c(pᵏ)| ≤ (id ⋆ id ⋆ id ⋆ id)(pᵏ)`.** -/
theorem abs_crossFun_prime_pow_le (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (k : ℕ) :
    |crossFun (p ^ k)| ≤ (idA * idA * idA * idA) (p ^ k) := by
  obtain ⟨r, hr, hmap⟩ := exists_crossRoots p
  have hB := congrArg (map (Int.castRingHom ℂ)) (bell_crossFun_mul p h5)
  rw [map_mul, map_one, hmap] at hB
  have hEq := S69.PsiLSeries.eq_of_mul_eq_one hB (geom4_mul r)
  have hc := norm_coeff_mul4_le (norm_coeff_geom_le (hr 0)) (norm_coeff_geom_le (hr 1))
    (norm_coeff_geom_le (hr 2)) (norm_coeff_geom_le (hr 3)) k
  rw [← hEq, coeff_map, coeff_bell, coeff_geomR_pow_four hp.out, eq_intCast,
    Complex.norm_intCast] at hc
  exact_mod_cast hc

/-- **`|c(n)| ≤ (id ⋆ id ⋆ id ⋆ id)(n)`**, the coefficients of `ζ(s − 1)⁴`. -/
theorem abs_crossFun_le (n : ℕ) : |crossFun n| ≤ (idA * idA * idA * idA) n := by
  refine abs_le_of_primePow crossFun_isMultiplicative idA4_isMultiplicative
    (fun p e hp he ↦ ?_) n
  have : Fact p.Prime := ⟨hp⟩
  rcases lt_or_ge p 5 with h5 | h5
  · have h := congrArg (coeff e) (bell_crossFun_of_lt p h5)
    simp only [coeff_bell, coeff_one, he.ne', ↓reduceIte] at h
    rw [h, abs_zero]
    exact idA4_nonneg _
  · exact abs_crossFun_prime_pow_le p h5 e

/-! ### Convergence and the identity on `Re s > 2` -/

theorem LSeriesSummable_idA4 {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable (fun n ↦ (((idA * idA * idA * idA) n : ℤ) : ℂ)) s := by
  have hI : LSeriesSummable (fun n ↦ (idA : ArithmeticFunction ℂ) n) s := by
    simpa [intCoe_apply] using LSeriesSummable_id hs
  have h4 := LSeriesSummable_mul (LSeriesSummable_mul (LSeriesSummable_mul hI hI) hI) hI
  rw [← intCoe_mul, ← intCoe_mul, ← intCoe_mul] at h4
  simpa [intCoe_apply] using h4

/-- **`Σ c(n) n^{−s}` converges absolutely on `Re s > 2`.** -/
theorem crossFunC_summable {s : ℂ} (hs : 2 < s.re) : LSeriesSummable crossFunC s := by
  refine LSeriesSummable_of_norm_le (LSeriesSummable_idA4 hs) fun n ↦ ?_
  rw [crossFunC, Complex.norm_intCast, Complex.norm_intCast]
  exact_mod_cast (abs_crossFun_le n).trans (le_abs_self _)

/-- **`L(H²(E_i × E_ρ), s) = ζ(s − 1)² · L(H¹(E_i) ⊗ H¹(E_ρ), s)`** on `Re s > 2`. -/
theorem LSeries_h2MixedFun {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n ↦ (h2MixedFun n : ℂ)) s = riemannZeta (s - 1) ^ 2 * LSeries crossFunC s := by
  set I : ArithmeticFunction ℂ := ↑idA
  set R : ArithmeticFunction ℂ := ↑crossFun
  have hcoe : (↑h2MixedFun : ArithmeticFunction ℂ) = I * I * R := by
    rw [h2MixedFun, intCoe_mul, intCoe_mul]
  have hI : (fun n ↦ I n) = fun n : ℕ ↦ (n : ℂ) := by
    funext n; simp [I, intCoe_apply]
  have hR : (fun n ↦ R n) = crossFunC := by
    funext n; simp [R, intCoe_apply, crossFunC]
  have sI : LSeriesSummable (fun n ↦ I n) s := hI ▸ LSeriesSummable_id hs
  have sR : LSeriesSummable (fun n ↦ R n) s := hR ▸ crossFunC_summable hs
  have h : (fun n ↦ (h2MixedFun n : ℂ)) = fun n ↦ (I * I * R) n := by
    funext n; rw [← hcoe, intCoe_apply]
  have s2 := LSeriesSummable_mul sI sI
  rw [h, LSeries_mul' s2 sR, LSeries_mul' sI sI, hI, hR, LSeries_id_eq hs]
  ring

/-- **The continued function of `CrossTerm.lean` is the Dirichlet series of `h2MixedFun`** on
`Re s > 2`. -/
theorem LSeries_h2MixedFun_eq_LH2Mixed (Lc : ContinuesToTwo crossFunC) {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n ↦ (h2MixedFun n : ℂ)) s = LH2Mixed Lc s := by
  rw [LSeries_h2MixedFun hs, LH2Mixed, Lc.eq_LSeries s hs]

/-! ### The Dirichlet inverse and non-vanishing on `Re s > 2` -/

/-- The local polynomial `det(1 − X·Frob_p)` at `p ≥ 5`, `1` at `p = 2, 3`. -/
noncomputable def crossInvBell (q : Nat.Primes) : PowerSeries ℤ :=
  haveI : Fact (q : ℕ).Prime := ⟨q.prop⟩
  if 5 ≤ (q : ℕ) then (crossPoly q : PowerSeries ℤ) else 1

theorem constantCoeff_crossInvBell (q : Nat.Primes) : constantCoeff (crossInvBell q) = 1 := by
  unfold crossInvBell
  split_ifs
  · exact constantCoeff_crossPoly _
  · exact map_one _

/-- **The Dirichlet inverse of `crossFun`**: Bell series `det(1 − X·Frob_p)` at `p ≥ 5`. -/
noncomputable def crossInv : ArithmeticFunction ℤ :=
  eulerProduct fun q : Nat.Primes => ofPowerSeries q (crossInvBell q)

theorem crossInv_isMultiplicative : crossInv.IsMultiplicative :=
  isMultiplicative_eulerProduct_ofPowerSeries _ constantCoeff_crossInvBell

theorem bell_crossInv (q : Nat.Primes) : TauTrack.bell q crossInv = crossInvBell q :=
  bell_eulerProduct _ constantCoeff_crossInvBell q

theorem bell_crossInv_of_le (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) :
    TauTrack.bell p crossInv = (crossPoly p : PowerSeries ℤ) := by
  have h := bell_crossInv ⟨p, hp.out⟩
  simp only [crossInvBell, h5, ↓reduceIte] at h
  exact h

theorem bell_crossInv_of_lt (p : ℕ) [hp : Fact p.Prime] (h5 : p < 5) :
    TauTrack.bell p crossInv = 1 := by
  have h := bell_crossInv ⟨p, hp.out⟩
  simp only [crossInvBell, not_le.mpr h5, ↓reduceIte] at h
  exact h

/-- **`crossFun ⋆ crossInv = 1`.** -/
theorem crossFun_mul_crossInv : crossFun * crossInv = 1 := by
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (crossFun_isMultiplicative.mul crossInv_isMultiplicative) _ isMultiplicative_one).mpr
    fun p i hp ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  rw [← coeff_bell p, ← coeff_bell p (1 : ArithmeticFunction ℤ), bell_mul hp, bell_one hp.one_lt]
  rcases lt_or_ge p 5 with h5 | h5
  · rw [bell_crossFun_of_lt p h5, bell_crossInv_of_lt p h5, mul_one]
  · rw [bell_crossInv_of_le p h5, bell_crossFun_mul p h5]

/-- **At `p ≥ 5`: `|c⁻¹(pᵏ)| ≤ (id ⋆ id ⋆ id ⋆ id)(pᵏ)`**: the coefficients of `∏ (1 − rⱼX)`. -/
theorem abs_crossInv_prime_pow_le (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (k : ℕ) :
    |crossInv (p ^ k)| ≤ (idA * idA * idA * idA) (p ^ k) := by
  obtain ⟨r, hr, hmap⟩ := exists_crossRoots p
  have hc := norm_coeff_mul4_le (norm_coeff_one_sub_le (hr 0)) (norm_coeff_one_sub_le (hr 1))
    (norm_coeff_one_sub_le (hr 2)) (norm_coeff_one_sub_le (hr 3)) k
  rw [← hmap, coeff_map, ← bell_crossInv_of_le p h5, coeff_bell, coeff_geomR_pow_four hp.out,
    eq_intCast, Complex.norm_intCast] at hc
  exact_mod_cast hc

theorem abs_crossInv_le (n : ℕ) : |crossInv n| ≤ (idA * idA * idA * idA) n := by
  refine abs_le_of_primePow crossInv_isMultiplicative idA4_isMultiplicative
    (fun p e hp he ↦ ?_) n
  have : Fact p.Prime := ⟨hp⟩
  rcases lt_or_ge p 5 with h5 | h5
  · have h := congrArg (coeff e) (bell_crossInv_of_lt p h5)
    simp only [coeff_bell, coeff_one, he.ne', ↓reduceIte] at h
    rw [h, abs_zero]
    exact idA4_nonneg _
  · exact abs_crossInv_prime_pow_le p h5 e

/-- `c⁻¹(n)` over `ℂ`. -/
noncomputable def crossInvC (n : ℕ) : ℂ := ((crossInv n : ℤ) : ℂ)

theorem crossInvC_summable {s : ℂ} (hs : 2 < s.re) : LSeriesSummable crossInvC s := by
  refine LSeriesSummable_of_norm_le (LSeriesSummable_idA4 hs) fun n ↦ ?_
  rw [crossInvC, Complex.norm_intCast, Complex.norm_intCast]
  exact_mod_cast (abs_crossInv_le n).trans (le_abs_self _)

/-- **`L(H¹ ⊗ H¹, s) · L(c⁻¹, s) = 1` on `Re s > 2`.** -/
theorem LSeries_crossFunC_mul_crossInvC {s : ℂ} (hs : 2 < s.re) :
    LSeries crossFunC s * LSeries crossInvC s = 1 := by
  have hR : (fun n ↦ (crossFun : ArithmeticFunction ℂ) n) = crossFunC := by
    funext n; simp [intCoe_apply, crossFunC]
  have hV : (fun n ↦ (crossInv : ArithmeticFunction ℂ) n) = crossInvC := by
    funext n; simp [intCoe_apply, crossInvC]
  rw [← hR, ← hV, ← LSeries_mul' (hR ▸ crossFunC_summable hs) (hV ▸ crossInvC_summable hs),
    ← intCoe_mul, crossFun_mul_crossInv, intCoe_one, one_eq_delta, LSeries_delta, Pi.one_apply]

/-- **The cross term has no zero on `Re s > 2`.** -/
theorem LSeries_crossFunC_ne_zero {s : ℂ} (hs : 2 < s.re) : LSeries crossFunC s ≠ 0 :=
  left_ne_zero_of_mul_eq_one (LSeries_crossFunC_mul_crossInvC hs)

end TauTrack.HodgeRho
