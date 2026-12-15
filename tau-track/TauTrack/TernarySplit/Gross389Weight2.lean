import TauTrack.TernarySplit.Glue
import TauTrack.BSDLadder.KroneckerTheta

/-!
# Ternary theta relations through weight 2: `θ_{S ⊕ 1} = θ_S·θ₁` and Sturm's bound

A positive-definite ternary form `S` has no scalar modular form of integral weight attached to it,
but `S ⊕ ⟨1⟩` does: when its Gram matrix `2S ⊕ 2` is an `EvenQuatGram N`, the theta series of
`S ⊕ ⟨1⟩` is a modular form of weight 2 on `Γ₀(N)`. This file is general in `S` and `N`.

* `ternTheta S = Σ R_S(n) qⁿ` and `theta1 = Σ_{z ∈ ℤ} q^{z²}` in `ℤ⟦q⟧`.
* `rep_eq_sum_antidiagonal`, `thetaZ_eq_mul`: **the convolution lemma**
  `θ_{S ⊕ 1} = θ_S·θ₁`, for every `c : EvenQuatGram N` whose form is `2(S(y) + d²)`.
* `mem_box_of_tf_le`: the ternary box `|yᵢ| ≤ bᵢ` that contains every `y` with `S(y) ≤ M`, read
  off the scaled inverse `A` of the quaternary form (Cauchy–Schwarz, `coord_sq_le`).
* `ternPow`, `ternCount_eq_of_ternPow`: the ternary counts `R_S(n)`, `n ≤ M`, from one packed
  histogram (the ternary form of `Kronecker.boxPow`).
* `eq_zero_of_mul_theta1_eq_zero`: division by `θ₁` in `ℤ⟦q⟧` (constant term `1`).
* `ternary_relation_of_sturm`: **a ternary theta relation `Σ aₜ R_{Sₜ}(n) = 0` holds for every `n`
  once it holds for `n ≤ 2·[SL₂(ℤ) : Γ₀(N)]/12`**, when every `Sₜ ⊕ ⟨1⟩` is an
  `EvenQuatGram N`. The weight-2 form `Σ aₜ θ_{Sₜ ⊕ 1} = (Σ aₜ θ_{Sₜ})·θ₁` vanishes by Sturm's
  bound (TauCeti's `ModularForm.eq_of_sturm_bound`), and then one divides by `θ₁`.

This replaces a half-integral-weight Sturm bound for the ternary forms, which the corpus does not
have, by the integral-weight bound for `S ⊕ ⟨1⟩` at level `N` (for Gross's lattices at a prime
`p ≡ 3 mod 4` or `5 mod 8`, observed `N = 8p`).

Classical links (recalled): J. Sturm, *On the congruence of modular forms* (1987); the product
`θ_S·θ₁` as the theta series of the orthogonal sum.
-/

open PowerSeries
open scoped BigOperators

namespace TauTrack.TernarySplit.Weight2

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.BSDLadder.Kronecker TauCeti.IntegralLattice

/-! ## The two theta series in `ℤ⟦q⟧` -/

/-- The theta series `θ_S = Σ R_S(n) qⁿ` of a ternary form, `R_S(n) = #{y : yᵀSy = n}`. -/
noncomputable def ternTheta (S : Matrix (Fin 3) (Fin 3) ℤ) : ℤ⟦X⟧ := mk fun n ↦ (R S n : ℤ)

theorem coeff_ternTheta (S : Matrix (Fin 3) (Fin 3) ℤ) (n : ℕ) :
    coeff n (ternTheta S) = (R S n : ℤ) := by
  rw [ternTheta, coeff_mk]

/-- `r₁(n) = #{z ∈ ℤ : z² = n}`. -/
noncomputable def r1 (n : ℕ) : ℕ := {z : ℤ | z ^ 2 = n}.ncard

/-- The unary theta series `θ₁ = Σ_{z ∈ ℤ} q^{z²}`. -/
noncomputable def theta1 : ℤ⟦X⟧ := mk fun n ↦ (r1 n : ℤ)

theorem coeff_theta1 (n : ℕ) : coeff n theta1 = (r1 n : ℤ) := by
  rw [theta1, coeff_mk]

theorem r1_zero : r1 0 = 1 := by
  have : {z : ℤ | z ^ 2 = ((0 : ℕ) : ℤ)} = {0} := by
    ext z
    simp
  rw [r1, this, Set.ncard_singleton]

theorem theta1_ne_zero : theta1 ≠ 0 := by
  intro h
  have := congrArg (coeff 0) h
  rw [coeff_theta1, r1_zero, map_zero] at this
  exact one_ne_zero this

/-- **Division by `θ₁`**: `ℤ⟦q⟧` is a domain and `θ₁ ≠ 0`. -/
theorem eq_zero_of_mul_theta1_eq_zero {P : ℤ⟦X⟧} (h : P * theta1 = 0) : P = 0 :=
  (mul_eq_zero.mp h).resolve_right theta1_ne_zero

/-- **Isometric ternary forms have the same counts**: if `U`, `V` are mutually inverse maps of
`ℤ³` (in practice `y ↦ Uy` with `U ∈ GL₃(ℤ)`) and `S′(y) = S(Uy)`, then `R_{S′} = R_S`. -/
theorem R_eq_of_iso (S' S : Matrix (Fin 3) (Fin 3) ℤ) (U V : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ)
    (hUV : ∀ y, U (V y) = y) (hVU : ∀ y, V (U y) = y)
    (h : ∀ y : ℤ × ℤ × ℤ, tf S' y.1 y.2.1 y.2.2 = tf S (U y).1 (U y).2.1 (U y).2.2) (n : ℕ) :
    R S' n = R S n := by
  refine Set.ncard_congr (fun y _ ↦ U y) (fun y hy ↦ ?_) (fun y y' _ _ hyy ↦ ?_) (fun z hz ↦ ?_)
  · simp only [ternSet, Set.mem_ofPred_eq] at hy ⊢
    rw [← h, hy]
  · rw [← hVU y, hyy, hVU]
  · refine ⟨V z, ?_, hUV z⟩
    simp only [ternSet, Set.mem_ofPred_eq] at hz ⊢
    rw [h, hUV, hz]

/-! ## Counting over boxes -/

/-- The number of `d` with `|d| ≤ b` and `d² = j`. -/
def sqCount (b : ℕ) (j : ℕ) : ℕ := sumZ b fun d ↦ if d ^ 2 = (j : ℤ) then 1 else 0

theorem r1_eq_sqCount {b j : ℕ} (hj : j ≤ b) : r1 j = sqCount b j := by
  classical
  have hset : {z : ℤ | z ^ 2 = (j : ℤ)} =
      ((Finset.Icc (-(b : ℤ)) b).filter fun z ↦ z ^ 2 = (j : ℤ) : Set ℤ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_Icc]
    constructor
    · intro h
      have h1 := abs_le_sq_int z
      refine ⟨abs_le.mp (h1.trans (by rw [h]; exact_mod_cast hj)), h⟩
    · exact fun h ↦ h.2
  rw [r1, hset, Set.ncard_coe_finset, Finset.card_filter, sqCount, sumZ_eq]

variable {N : ℕ}

/-- The quaternary form of an `EvenQuatGram` is nonnegative. -/
theorem qf_nonneg (c : EvenQuatGram N) (a b e d : ℤ) : 0 ≤ qf c.G a b e d := by
  have h := c.norm_point (a, b, e, d)
  rw [norm_apply] at h
  have hs : 0 ≤ c.lattice.form (c.point (a, b, e, d) : Fin 4 → ℚ)
      (c.point (a, b, e, d) : Fin 4 → ℚ) := by
    have hp := c.isPosDef_lattice
    rw [isPosDef_iff] at hp
    by_cases hz : (c.point (a, b, e, d) : Fin 4 → ℚ) = 0
    · rw [hz]
      simp
    · exact (hp _ hz).le
  rw [h] at hs
  exact_mod_cast hs

/-- **Cauchy–Schwarz in integer coordinates**: `N·xᵢ² ≤ Q(x)·Aᵢᵢ`. -/
theorem sq_le_qf_mul (c : EvenQuatGram N) [NeZero N] (a b e d : ℤ) (i : Fin 4) :
    (N : ℤ) * (![a, b, e, d] i) ^ 2 ≤ qf c.G a b e d * c.A i i := by
  have h := c.coord_sq_le (c.point (a, b, e, d) : Fin 4 → ℚ) i
  rw [← norm_apply, c.norm_point] at h
  have hx : ((c.point (a, b, e, d) : Fin 4 → ℚ) i) = ((![a, b, e, d] i : ℤ) : ℚ) := by
    rw [EvenQuatGram.point, c.coe_coordEquiv]
  rw [hx] at h
  exact_mod_cast h

/-! ## The ternary form inside `S ⊕ ⟨1⟩` -/

section Ternary

variable (c : EvenQuatGram N) (S : Matrix (Fin 3) (Fin 3) ℤ)
  (hqf : ∀ a b e d, qf c.G a b e d = 2 * (tf S a b e + d ^ 2))
include hqf

theorem tf_nonneg (a b e : ℤ) : 0 ≤ tf S a b e := by
  have h := qf_nonneg c a b e 0
  rw [hqf] at h
  linarith

/-- `N·yᵢ² ≤ 2·S(y)·Aᵢᵢ` for the coordinates `y = (y₀, y₁, y₂)`. -/
theorem sq_le_tf_mul [NeZero N] (a b e : ℤ) (i : Fin 3) :
    (N : ℤ) * (![a, b, e] i) ^ 2 ≤ 2 * tf S a b e * c.A i.castSucc i.castSucc := by
  have h := sq_le_qf_mul c a b e 0 i.castSucc
  rw [hqf] at h
  fin_cases i <;> simpa using h

/-- **The ternary box**: every `y` with `S(y) ≤ M` lies in `|yᵢ| ≤ bᵢ` once
`2M·Aᵢᵢ < N(bᵢ + 1)²` (and `Aᵢᵢ ≥ 0`). -/
theorem mem_box_of_tf_le [NeZero N] {M b0 b1 b2 : ℕ} (hA : ∀ i, 0 ≤ c.A i i)
    (h0 : 2 * (M : ℤ) * c.A 0 0 < N * ((b0 : ℤ) + 1) ^ 2)
    (h1 : 2 * (M : ℤ) * c.A 1 1 < N * ((b1 : ℤ) + 1) ^ 2)
    (h2 : 2 * (M : ℤ) * c.A 2 2 < N * ((b2 : ℤ) + 1) ^ 2) {a b e : ℤ} (h : tf S a b e ≤ M) :
    (-(b0 : ℤ) ≤ a ∧ a ≤ b0) ∧ (-(b1 : ℤ) ≤ b ∧ b ≤ b1) ∧ (-(b2 : ℤ) ≤ e ∧ e ≤ b2) := by
  have hN : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have key : ∀ (i : Fin 3) (bi : ℕ),
      2 * (M : ℤ) * c.A i.castSucc i.castSucc < N * ((bi : ℤ) + 1) ^ 2 →
      -(bi : ℤ) ≤ ![a, b, e] i ∧ ![a, b, e] i ≤ bi := by
    intro i bi hi
    have hs := sq_le_tf_mul c S hqf a b e i
    have hle : 2 * tf S a b e * c.A i.castSucc i.castSucc ≤
        2 * (M : ℤ) * c.A i.castSucc i.castSucc :=
      mul_le_mul_of_nonneg_right (by linarith) (hA _)
    apply abs_le_of_sq_lt
    by_contra hge
    have hge' := not_lt.mp hge
    nlinarith
  exact ⟨key 0 b0 h0, key 1 b1 h1, key 2 b2 h2⟩

/-- In a box of half-width `b ≥ 2m·Σ|Aᵢᵢ|`, every `y` with `S(y) ≤ m`. -/
theorem mem_box_of_tf_le_abs [NeZero N] {m b : ℕ}
    (hb : 2 * (m : ℤ) * (|c.A 0 0| + |c.A 1 1| + |c.A 2 2| + |c.A 3 3|) ≤ b) {a b' e : ℤ}
    (h : tf S a b' e ≤ m) :
    (-(b : ℤ) ≤ a ∧ a ≤ b) ∧ (-(b : ℤ) ≤ b' ∧ b' ≤ b) ∧ (-(b : ℤ) ≤ e ∧ e ≤ b) := by
  have hN : (1 : ℤ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have ht := tf_nonneg c S hqf a b' e
  have hsum : 0 ≤ |c.A 0 0| + |c.A 1 1| + |c.A 2 2| + |c.A 3 3| := by positivity
  have key : ∀ i : Fin 3, -(b : ℤ) ≤ ![a, b', e] i ∧ ![a, b', e] i ≤ b := by
    intro i
    have hs := sq_le_tf_mul c S hqf a b' e i
    have habs : c.A i.castSucc i.castSucc ≤
        |c.A 0 0| + |c.A 1 1| + |c.A 2 2| + |c.A 3 3| := by
      fin_cases i <;> simp <;> linarith [abs_nonneg (c.A 0 0), abs_nonneg (c.A 1 1),
        abs_nonneg (c.A 2 2), abs_nonneg (c.A 3 3), le_abs_self (c.A 0 0),
        le_abs_self (c.A 1 1), le_abs_self (c.A 2 2)]
    have h1 : 2 * tf S a b' e * c.A i.castSucc i.castSucc ≤
        2 * tf S a b' e * (|c.A 0 0| + |c.A 1 1| + |c.A 2 2| + |c.A 3 3|) :=
      mul_le_mul_of_nonneg_left habs (by linarith)
    have h2 : 2 * tf S a b' e * (|c.A 0 0| + |c.A 1 1| + |c.A 2 2| + |c.A 3 3|) ≤
        2 * (m : ℤ) * (|c.A 0 0| + |c.A 1 1| + |c.A 2 2| + |c.A 3 3|) :=
      mul_le_mul_of_nonneg_right (by linarith) hsum
    have h3 : (![a, b', e] i) ^ 2 ≤ (N : ℤ) * (![a, b', e] i) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hN
    exact abs_le.mp ((abs_le_sq_int _).trans (by linarith))
  exact ⟨key 0, key 1, key 2⟩

/-- Pointwise form of the convolution: `[S(y) + d² = m] = Σ_{i + j = m} [S(y) = i]·[d² = j]`. -/
theorem ite_qf_eq_sum (m : ℕ) (a b e d : ℤ) :
    (if qf c.G a b e d = ((2 * m : ℕ) : ℤ) then 1 else 0) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (if tf S a b e = (p.1 : ℤ) then 1 else 0) * (if d ^ 2 = (p.2 : ℤ) then 1 else 0) := by
  have ht := tf_nonneg c S hqf a b e
  have hd : 0 ≤ d ^ 2 := sq_nonneg d
  simp_rw [ite_zero_mul_ite_zero, one_mul]
  rw [hqf]
  by_cases hm : tf S a b e + d ^ 2 = m
  · rw [ite_eq_left (by push_cast; rw [hm]), Finset.sum_eq_single ((tf S a b e).toNat, (d ^ 2).toNat)]
    · rw [ite_eq_left ⟨by simp [ht], by simp [hd]⟩]
    · rintro ⟨i, j⟩ _ hne
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      apply hne
      simp [h1, h2]
    · intro hmem
      exfalso
      apply hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
  · rw [ite_eq_right (by push_cast; omega)]
    refine (Finset.sum_eq_zero fun p hp ↦ ?_).symm
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    apply hm
    rw [h1, h2]
    exact_mod_cast hp

/-- **The convolution lemma**: `r_{S ⊕ 1}(2m) = Σ_{i + j = m} R_S(i)·r₁(j)`. -/
theorem rep_eq_sum_antidiagonal [NeZero N] (m : ℕ) :
    c.lattice.representationNumber (2 * m) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, R S p.1 * r1 p.2 := by
  set K : ℤ := |c.A 0 0| + |c.A 1 1| + |c.A 2 2| + |c.A 3 3| with hK
  set b : ℕ := (2 * m * K).toNat + m with hb
  have hK0 : 0 ≤ K := by positivity
  have hbK : 2 * (m : ℤ) * K ≤ b := by
    rw [hb]
    push_cast
    have := Int.self_le_toNat (2 * (m : ℤ) * K)
    omega
  have hN : (1 : ℤ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hbox : ∀ i, ((2 * m : ℕ) : ℤ) * c.A i i < N * ((b : ℤ) + 1) ^ 2 := by
    intro i
    have hi : c.A i i ≤ K := by
      rw [hK]
      fin_cases i <;> simp <;> linarith [abs_nonneg (c.A 0 0), abs_nonneg (c.A 1 1),
        abs_nonneg (c.A 2 2), abs_nonneg (c.A 3 3), le_abs_self (c.A 0 0),
        le_abs_self (c.A 1 1), le_abs_self (c.A 2 2), le_abs_self (c.A 3 3)]
    have h1 : ((2 * m : ℕ) : ℤ) * c.A i i ≤ 2 * (m : ℤ) * K := by
      push_cast
      exact mul_le_mul_of_nonneg_left hi (by positivity)
    have h2 : ((b : ℤ) + 1) ≤ ((b : ℤ) + 1) ^ 2 := by nlinarith
    have h3 : ((b : ℤ) + 1) ^ 2 ≤ N * ((b : ℤ) + 1) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hN
    linarith
  rw [show (2 * (m : ℚ)) = ((2 * m : ℕ) : ℚ) by push_cast; ring,
    c.representationNumber_eq_shellCount (2 * m) b b b b (hbox 0) (hbox 1) (hbox 2) (hbox 3)]
  have hR : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m, R S p.1 * r1 p.2 = ternCount S b b b p.1 * sqCount b p.2 := by
    rintro ⟨i, j⟩ hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [r1_eq_sqCount (show j ≤ b by omega), R, ncard_ternSet_eq S i b b b fun a b' e h ↦
      mem_box_of_tf_le_abs c S hqf hbK (by rw [h]; exact_mod_cast (show i ≤ m by omega))]
  rw [Finset.sum_congr rfl hR]
  simp only [shellCount, ternCount, sqCount, sumZ_eq]
  simp_rw [ite_qf_eq_sum c S hqf m, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.HasAntidiagonal.antidiagonal m)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm (s := Finset.HasAntidiagonal.antidiagonal m)]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [Finset.sum_comm (s := Finset.HasAntidiagonal.antidiagonal m)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_comm (s := Finset.HasAntidiagonal.antidiagonal m)]

/-- **The convolution lemma**: `θ_{S ⊕ 1} = θ_S·θ₁` in `ℤ⟦q⟧`. -/
theorem thetaZ_eq_mul [NeZero N] : thetaZ c = ternTheta S * theta1 := by
  ext m
  rw [coeff_thetaZ, coeff_mul, rep_eq_sum_antidiagonal c S hqf m]
  push_cast
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coeff_ternTheta, coeff_theta1]

end Ternary

/-! ## Ternary counts from one packed histogram -/

/-- `B ^ q` if `0 ≤ q ≤ M`, and `0` otherwise. -/
def tpow (B M : ℕ) (q : ℤ) : ℕ := if 0 ≤ q ∧ q ≤ (M : ℤ) then B ^ q.toNat else 0

/-- The sum of `B ^ f(y)` over the points `y` of the box `|yᵢ| ≤ bᵢ` with `0 ≤ f(y) ≤ M`. -/
def ternPow (B M : ℕ) (f : ℤ → ℤ → ℤ → ℤ) (b0 b1 b2 : ℕ) : ℕ :=
  sumZK b0 fun a ↦ sumZK b1 fun b ↦ sumZK b2 fun e ↦ tpow B M (f a b e)

theorem sum_ite_mul_pow_tpow (B M : ℕ) (q : ℤ) :
    ∑ m ∈ Finset.range (M + 1), (if q = (m : ℤ) then 1 else 0) * B ^ m = tpow B M q := by
  rw [tpow]
  split_ifs with h
  · obtain ⟨h0, hM⟩ := h
    rw [Finset.sum_eq_single q.toNat]
    · rw [ite_eq_left (by omega), one_mul]
    · intro m _ hne
      rw [ite_eq_right (by omega), zero_mul]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [ite_eq_right (fun e ↦ h ⟨by omega, by omega⟩), zero_mul]

/-- **The packed histogram is the generating polynomial of the ternary counts at `B`.** -/
theorem ternPow_eq_sum (B M : ℕ) (S : Matrix (Fin 3) (Fin 3) ℤ) (b0 b1 b2 : ℕ) :
    ternPow B M (tf S) b0 b1 b2 =
      ∑ m ∈ Finset.range (M + 1), ternCount S b0 b1 b2 (m : ℤ) * B ^ m := by
  simp only [ternPow, sumZK_eq, ternCount, sumZ_mul, sum_sumZ_comm, sum_ite_mul_pow_tpow]

theorem ternCount_le (S : Matrix (Fin 3) (Fin 3) ℤ) (b0 b1 b2 : ℕ) (n : ℤ) :
    ternCount S b0 b1 b2 n ≤ (2 * b0 + 1) * ((2 * b1 + 1) * (2 * b2 + 1)) := by
  rw [ternCount]
  refine sumZ_le _ _ _ fun a ↦ sumZ_le _ _ _ fun b ↦ ?_
  calc sumZ b2 (fun e ↦ if tf S a b e = n then 1 else 0) ≤ (2 * b2 + 1) * 1 :=
        sumZ_le _ _ _ fun e ↦ by split_ifs <;> simp
    _ = 2 * b2 + 1 := mul_one _

/-- Base-`B` digits are unique: two sums `Σ_{m ≤ M} xₘ Bᵐ`, `Σ_{m ≤ M} yₘ Bᵐ` with digits
below `B` agree only if the digits do. -/
theorem digits_eq_of_sum_eq {B M : ℕ} (hB : 1 < B) {x y : ℕ → ℕ} (hx : ∀ m ≤ M, x m < B)
    (hy : ∀ m ≤ M, y m < B)
    (h : ∑ m ∈ Finset.range (M + 1), x m * B ^ m = ∑ m ∈ Finset.range (M + 1), y m * B ^ m)
    {m : ℕ} (hm : m ≤ M) : x m = y m := by
  have hlt : ∀ (z : ℕ → ℕ), (∀ m ≤ M, z m < B) → ∀ d ∈ (List.range (M + 1)).map z, d < B := by
    intro z hz d hd
    rw [List.mem_map] at hd
    obtain ⟨k, hk, rfl⟩ := hd
    exact hz k (by rw [List.mem_range] at hk; omega)
  have hL := Nat.ofDigits_inj_of_len_eq hB (by simp) (hlt x hx) (hlt y hy)
    (by rw [ofDigits_map_range, ofDigits_map_range, h])
  have := congrArg (fun l ↦ l.getD m 0) hL
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show m < M + 1 by omega), Option.map_some, Option.getD_some] at this
  exact this

/-- **The ternary counts are the digits of the packed histogram.** -/
theorem ternCount_eq_of_ternPow {B M : ℕ} (hB : 1 < B) (S : Matrix (Fin 3) (Fin 3) ℤ)
    (b0 b1 b2 : ℕ) (sh : List ℕ) (hlen : sh.length = M + 1) (hsh : ∀ x ∈ sh, x < B)
    (hbox : (2 * b0 + 1) * ((2 * b1 + 1) * (2 * b2 + 1)) < B)
    (h : ternPow B M (tf S) b0 b1 b2 = pack B sh) {m : ℕ} (hm : m ≤ M) :
    ternCount S b0 b1 b2 m = sh.getD m 0 := by
  have hsh' : sh = (List.range (M + 1)).map fun k ↦ sh.getD k 0 := by
    refine List.ext_getElem (by simp [hlen]) fun k h1 h2 ↦ ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  refine digits_eq_of_sum_eq (x := fun k ↦ ternCount S b0 b1 b2 k) (y := fun k ↦ sh.getD k 0) hB
    (fun k _ ↦ (ternCount_le S b0 b1 b2 _).trans_lt hbox) (fun k hk ↦ ?_) ?_ hm
  · have hk' : k < sh.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    exact hsh _ (List.getElem_mem hk')
  · rw [← ternPow_eq_sum, h, pack_eq_ofDigits, ← ofDigits_map_range, ← hsh']

/-- `R_S(n) = ternCount` over the box of `mem_box_of_tf_le`, for `n ≤ M`. -/
theorem R_eq_ternCount [NeZero N] (c : EvenQuatGram N) (S : Matrix (Fin 3) (Fin 3) ℤ)
    (hqf : ∀ a b e d, qf c.G a b e d = 2 * (tf S a b e + d ^ 2)) {M b0 b1 b2 : ℕ}
    (hA : ∀ i, 0 ≤ c.A i i) (h0 : 2 * (M : ℤ) * c.A 0 0 < N * ((b0 : ℤ) + 1) ^ 2)
    (h1 : 2 * (M : ℤ) * c.A 1 1 < N * ((b1 : ℤ) + 1) ^ 2)
    (h2 : 2 * (M : ℤ) * c.A 2 2 < N * ((b2 : ℤ) + 1) ^ 2) {n : ℕ} (hn : n ≤ M) :
    R S n = ternCount S b0 b1 b2 n := by
  rw [R, ncard_ternSet_eq S n b0 b1 b2 fun a b e h ↦
    mem_box_of_tf_le c S hqf hA h0 h1 h2 (by rw [h]; exact_mod_cast hn)]

/-- **`R_S(n)` for `n ≤ M` from one packed histogram**, for `S` inside an `EvenQuatGram N`. -/
theorem R_eq_of_ternPow [NeZero N] (c : EvenQuatGram N) (S : Matrix (Fin 3) (Fin 3) ℤ)
    (hqf : ∀ a b e d, qf c.G a b e d = 2 * (tf S a b e + d ^ 2)) {B M b0 b1 b2 : ℕ}
    (hA : ∀ i, 0 ≤ c.A i i) (h0 : 2 * (M : ℤ) * c.A 0 0 < N * ((b0 : ℤ) + 1) ^ 2)
    (h1 : 2 * (M : ℤ) * c.A 1 1 < N * ((b1 : ℤ) + 1) ^ 2)
    (h2 : 2 * (M : ℤ) * c.A 2 2 < N * ((b2 : ℤ) + 1) ^ 2) (hB : 1 < B)
    (f : ℤ → ℤ → ℤ → ℤ) (hf : ∀ a b e, tf S a b e = f a b e) (sh : List ℕ)
    (hlen : sh.length = M + 1) (hsh : ∀ x ∈ sh, x < B)
    (hbox : (2 * b0 + 1) * ((2 * b1 + 1) * (2 * b2 + 1)) < B)
    (h : ternPow B M f b0 b1 b2 = pack B sh) {n : ℕ} (hn : n ≤ M) :
    R S n = sh.getD n 0 := by
  have hfun : tf S = f := funext fun a ↦ funext fun b ↦ funext fun e ↦ hf a b e
  rw [R_eq_ternCount c S hqf hA h0 h1 h2 hn,
    ternCount_eq_of_ternPow hB S b0 b1 b2 sh hlen hsh hbox (hfun ▸ h) hn]

/-- The number of points of the box `|yᵢ| ≤ bᵢ`. -/
def boxCard (b : ℕ × ℕ × ℕ) : ℕ := (2 * b.1 + 1) * ((2 * b.2.1 + 1) * (2 * b.2.2 + 1))

theorem sum_ternCount_lt {B : ℕ} {ι : Type*} [Fintype ι] (S : ι → Matrix (Fin 3) (Fin 3) ℤ)
    (b : ι → ℕ × ℕ × ℕ) (hb : ∑ t, boxCard (b t) < B) (k : ℕ) :
    ∑ t, ternCount (S t) (b t).1 (b t).2.1 (b t).2.2 k < B :=
  (Finset.sum_le_sum fun t _ ↦ ternCount_le (S t) _ _ _ k).trans_lt hb

/-- **Two families of ternary counts agree up to `q^M` when their packed histograms have equal
sums**: if `ternPow B M (tf Sₜ) bₜ = pack B shₜ` for each form and
`Σₜ pack B shₜ = Σₛ pack B sh′ₛ` (one comparison of two integers), then
`Σₜ ternCountₜ(m) = Σₛ ternCount′ₛ(m)` for every `m ≤ M`, provided `B` exceeds the total number
of box points on each side. -/
theorem sum_ternCount_eq_of_pack {B M : ℕ} (hB : 1 < B) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : ι → Matrix (Fin 3) (Fin 3) ℤ) (b : ι → ℕ × ℕ × ℕ) (sh : ι → List ℕ)
    (S' : κ → Matrix (Fin 3) (Fin 3) ℤ) (b' : κ → ℕ × ℕ × ℕ) (sh' : κ → List ℕ)
    (h : ∀ t, ternPow B M (tf (S t)) (b t).1 (b t).2.1 (b t).2.2 = pack B (sh t))
    (h' : ∀ t, ternPow B M (tf (S' t)) (b' t).1 (b' t).2.1 (b' t).2.2 = pack B (sh' t))
    (hbox : ∑ t, boxCard (b t) < B) (hbox' : ∑ t, boxCard (b' t) < B)
    (hpack : ∑ t, pack B (sh t) = ∑ t, pack B (sh' t)) {m : ℕ} (hm : m ≤ M) :
    ∑ t, ternCount (S t) (b t).1 (b t).2.1 (b t).2.2 m =
      ∑ t, ternCount (S' t) (b' t).1 (b' t).2.1 (b' t).2.2 m := by
  refine digits_eq_of_sum_eq (x := fun k ↦ ∑ t, ternCount (S t) (b t).1 (b t).2.1 (b t).2.2 k)
    (y := fun k ↦ ∑ t, ternCount (S' t) (b' t).1 (b' t).2.1 (b' t).2.2 k) hB
    (fun k _ ↦ sum_ternCount_lt S b hbox k) (fun k _ ↦ sum_ternCount_lt S' b' hbox' k) ?_ hm
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range (M + 1))]
  simp only [← ternPow_eq_sum, h, h', hpack]

/-! ## Sturm's bound for ternary relations -/

open ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup in
/-- **A ternary theta relation from finitely many coefficients, through weight 2.**
If every `Sₜ ⊕ ⟨1⟩` is an even quaternary form of level `N` (`hqf`), then
`Σₜ aₜ R_{Sₜ}(n) = 0` for all `n ≤ 2·[SL₂(ℤ) : Γ₀(N)]/12` implies `Σₜ aₜ θ_{Sₜ} = 0`.
The form `Σ aₜ θ_{Sₜ ⊕ 1} = (Σ aₜ θ_{Sₜ})·θ₁ ∈ M₂(Γ₀(N))` vanishes by Sturm's bound; then divide
by `θ₁`. -/
theorem ternary_relation_of_sturm [NeZero N] {ι : Type*} [Fintype ι] (c : ι → EvenQuatGram N)
    (S : ι → Matrix (Fin 3) (Fin 3) ℤ)
    (hqf : ∀ t a b e d, qf (c t).G a b e d = 2 * (tf (S t) a b e + d ^ 2)) (a : ι → ℤ)
    (h : ∀ n ≤ 2 * (Gamma0 N).index / 12, ∑ t, a t * (R (S t) n : ℤ) = 0) :
    ∑ t, a t • ternTheta (S t) = 0 := by
  set P : ℤ⟦X⟧ := ∑ t, a t • ternTheta (S t) with hP
  have hcoeffP : ∀ n, coeff n P = ∑ t, a t * (R (S t) n : ℤ) := by
    intro n
    rw [hP, map_sum]
    simp [coeff_ternTheta]
  have h1 := TauCeti.one_mem_strictPeriods_Gamma0_map N
  set F : ModularForm ((Gamma0 N).map (mapGL ℝ)) 2 := ∑ t, a t • (c t).thetaForm with hF
  have hqF : qExpansion 1 F = PowerSeries.map (Int.castRingHom ℂ) (P * theta1) := by
    rw [← ModularForm.qExpansionAddHom_apply one_pos h1, hF, map_sum, hP, Finset.sum_mul,
      map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_zsmul, ModularForm.qExpansionAddHom_apply, ← map_thetaZ, thetaZ_eq_mul (c t) (S t)
      (hqf t), smul_mul_assoc, map_zsmul]
  have hF0 : F = 0 := by
    refine ModularForm.eq_of_sturm_bound F 0 fun i hi ↦ ?_
    rw [Subgroup.card_quotient_mapGL_eq_index] at hi
    have hi' : i ≤ 2 * (Gamma0 N).index / 12 := by
      have : ((2 : ℤ) * ((Gamma0 N).index : ℤ)).toNat = 2 * (Gamma0 N).index := by omega
      simpa [this] using hi
    rw [CongruenceSubgroup.strictWidthInfty_Gamma0, hqF, FunLike.coe_zero,
      UpperHalfPlane.qExpansion_zero, map_zero, coeff_map, coeff_mul]
    rw [Finset.sum_eq_zero fun p hp ↦ ?_]
    · simp
    · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [hcoeffP, h p.1 (by omega), zero_mul]
  have hPt : P * theta1 = 0 := by
    apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
    rw [← hqF, hF0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero]
  exact eq_zero_of_mul_theta1_eq_zero hPt

end TauTrack.TernarySplit.Weight2
