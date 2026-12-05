import TauCeti.RingTheory.LambdaRing.Adams
import TauTrack.S73.HopfEInvariant
import Mathlib.Algebra.Group.Nat.Hom
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# `K(ℂP²)` as a λ-ring, and its Adams operations

S73 (`docs/S73-PLAN.md` §8.10), proposal (A′) of §8.9. The two-cell ψ-ring of weight `1` with
`b_k = C(k, 2)` (`HopfEInvariant.gen_one`) was written down by hand. Here it is derived from
TauCeti's λ-ring theory.

* **Line-generated pre-λ rings** (`IsLineGenerating`). Suppose a pre-λ ring is generated as an
  additive group by line elements that are closed under products. Then every `ψᵏ` (`k ≥ 1`) is
  multiplicative (`IsLineGenerating.adams_mul`) and `ψᵏ ∘ ψˡ = ψᵏˡ`
  (`IsLineGenerating.adams_adams`). TauCeti's `Adams.lean` records both laws as properties of
  special λ-rings and does not prove them. Here they come from `ψᵏ l = lᵏ` on lines. Example:
  TauCeti's line-monomial structure on `ℤ[M]` (`isLineGenerating_lineMonomial`).
* **`(L − 1)³` generates a λ-ideal of `ℤ[L]`** (`isLambdaIdeal_cube`). The ideal is spanned
  additively by `Lᵐ(L − 1)³ = L^{m+3} − 3L^{m+2} + 3L^{m+1} − L^m`. Its total operation is `1`
  modulo the ideal by one identity, `key_identity`:
  `(1 + u³s)(1 + us)³ − (1 + u²s)³(1 + s) = (u − 1)³ · s(1 − u³s²)`.
* **`K(ℂP²) = ℤ[L]/((L − 1)³)`** (`K`, `lam`) with TauCeti's quotient pre-λ structure. The
  class `x = L − 1` has `x³ = 0`. Then `ψᵏ x = (1 + x)ᵏ − 1 = k x + C(k, 2) x²` (`adams_x`),
  `ψᵏ x² = k² x²` (`adams_x_sq`) and `λ² x = −x` (`lambda_two_x`). The congruence
  `ψ² x − x² = −2 λ² x` is TauCeti's `adams_two`, which holds in every pre-λ ring. It is the
  λ-ring reason for `b(2) ≡ h (mod 2)`.
* **`1, x, x²` is a basis** (`basisK`). A matrix representation `L ↦ 1 + N` with `N³ = 0`
  (`toMat`) reads off the coefficients.
* **`K̃(ℂP²)` is the two-cell ψ-ring** (`e`, `e_injective`, `e_mul`, `mem_range_e_iff`,
  `adams_e`). `TwoCell 1` embeds onto the augmentation ideal, multiplicatively, and TauCeti's
  `ψᵏ` restricts to `TwoCell.psi 1 k (gen 1 k)`. So the `r = 1` witness of
  `HopfEInvariant.adamsAtiyah_hypotheses_iff` is TauCeti's Adams operations on `K(ℂP²)`. The
  cocycle law then follows from `ψᵏψˡ = ψᵏˡ` (`isPsiCocycle_gen_one_of_lambda`).

Classical: Atiyah, *K-theory* (1967), `K(ℂPⁿ) = ℤ[L]/((L − 1)^{n+1})`; Adams (1962) and
Adams–Atiyah (1966) for the Adams operations `[memory]`. TauCeti supplies pre-λ structures,
line-monomial structures, λ-ideals and quotients, and Adams operations with Newton's formulas.
-/

namespace TauTrack.S73.ComplexProjectiveK

open TauCeti PreLambdaStructure PowerSeries MonoidAlgebra
open TauTrack.S73.HopfEInvariant

noncomputable section

/-! ## Line-generated pre-λ rings -/

section LineGenerated

variable {R : Type*} [CommRing R]

/-- `s` generates `R` additively, consists of line elements, and is closed under products. -/
structure IsLineGenerating (Λ : PreLambdaStructure R) (s : Set R) : Prop where
  closure_eq : AddSubgroup.closure s = ⊤
  isLine : ∀ l ∈ s, Λ.IsLine l
  mul_mem : ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s

variable {Λ : PreLambdaStructure R} {s : Set R}

theorem IsLineGenerating.pow_mem (h : IsLineGenerating Λ s) {a : R} (ha : a ∈ s) {n : ℕ}
    (hn : n ≠ 0) : a ^ n ∈ s := by
  induction n with
  | zero => exact absurd rfl hn
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simpa using ha
    · rw [pow_succ]
      exact h.mul_mem _ (ih hpos.ne') _ ha

theorem IsLineGenerating.mem_closure (h : IsLineGenerating Λ s) (z : R) :
    z ∈ AddSubgroup.closure s :=
  h.closure_eq ▸ AddSubgroup.mem_top z

/-- **`ψᵏ ∘ ψˡ = ψᵏˡ`** in a line-generated pre-λ ring. -/
theorem IsLineGenerating.adams_adams (h : IsLineGenerating Λ s) {k l : ℕ} (hk : k ≠ 0)
    (hl : l ≠ 0) (z : R) : Λ.adams k (Λ.adams l z) = Λ.adams (k * l) z := by
  induction h.mem_closure z using AddSubgroup.closure_induction with
  | mem a ha =>
    rw [(h.isLine a ha).adams_eq_pow hl, (h.isLine _ (h.pow_mem ha hl)).adams_eq_pow hk,
      (h.isLine a ha).adams_eq_pow (mul_ne_zero hk hl), ← pow_mul, mul_comm l k]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
  | neg a _ ha => rw [map_neg, map_neg, map_neg, ha]

/-- **`ψᵏ` is multiplicative** in a line-generated pre-λ ring. -/
theorem IsLineGenerating.adams_mul (h : IsLineGenerating Λ s) {k : ℕ} (hk : k ≠ 0) (z w : R) :
    Λ.adams k (z * w) = Λ.adams k z * Λ.adams k w := by
  induction h.mem_closure z using AddSubgroup.closure_induction with
  | mem a ha =>
    induction h.mem_closure w using AddSubgroup.closure_induction with
    | mem b hb =>
      rw [(h.isLine _ (h.mul_mem a ha b hb)).adams_eq_pow hk, (h.isLine a ha).adams_eq_pow hk,
        (h.isLine b hb).adams_eq_pow hk, mul_pow]
    | zero => simp
    | add b c _ _ hb hc => rw [mul_add, map_add, map_add, hb, hc, mul_add]
    | neg b _ hb => rw [mul_neg, map_neg, map_neg, hb, mul_neg]
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, map_add, map_add, ha, hb, add_mul]
  | neg a _ ha => rw [neg_mul, map_neg, map_neg, ha, neg_mul]

/-- `ψᵏ` as a ring endomorphism, when `1` is also a line. -/
def IsLineGenerating.adamsRingHom (h : IsLineGenerating Λ s) (h1 : Λ.IsLine 1) {k : ℕ}
    (hk : k ≠ 0) : R →+* R where
  toFun := Λ.adams k
  map_one' := by rw [h1.adams_eq_pow hk, one_pow]
  map_mul' := h.adams_mul hk
  map_zero' := map_zero _
  map_add' := map_add _

@[simp]
theorem IsLineGenerating.adamsRingHom_apply (h : IsLineGenerating Λ s) (h1 : Λ.IsLine 1)
    {k : ℕ} (hk : k ≠ 0) (z : R) : h.adamsRingHom h1 hk z = Λ.adams k z := rfl

/-- TauCeti's line-monomial structure on `ℤ[M]` is line-generated by the monomials. -/
theorem isLineGenerating_lineMonomial (M : Type*) [CommMonoid M] :
    IsLineGenerating (lineMonomial M) (Set.range (of ℤ M)) where
  closure_eq := addSubgroupClosure_range_of
  isLine := by
    rintro _ ⟨m, rfl⟩
    exact isLine_lineMonomial_of m
  mul_mem := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a * b, map_mul _ a b⟩

end LineGenerated

/-! ## `(L − 1)³` generates a λ-ideal of `ℤ[L]` -/

/-- The integral monoid algebra `ℤ[L]` of `Multiplicative ℕ`. -/
abbrev RL : Type := MonoidAlgebra ℤ (Multiplicative ℕ)

/-- The line `L = [ofAdd 1]`. -/
def L : RL := of ℤ _ (Multiplicative.ofAdd 1)

theorem of_ofAdd (n : ℕ) : of ℤ (Multiplicative ℕ) (Multiplicative.ofAdd n) = L ^ n := by
  rw [L, ← map_pow, ← ofAdd_nsmul, smul_eq_mul, mul_one]

/-- The ideal `((L − 1)³)`. -/
def idealCube : Ideal RL := Ideal.span {(L - 1) ^ 3}

/-- **The key identity.** If `(u − 1)³ = 0` then `(1 + u³s)(1 + us)³ = (1 + u²s)³(1 + s)`: the
difference is `(u − 1)³ · s(1 − u³s²)`. -/
theorem key_identity {A : Type*} [CommRing A] {u : A} (hu : (u - 1) ^ 3 = 0) (s : A) :
    (1 + u ^ 3 * s) * (1 + u * s) ^ 3 = (1 + u ^ 2 * s) ^ 3 * (1 + s) := by
  linear_combination (s - s ^ 3 * u ^ 3) * hu

/-- The elements whose total operation is `1` modulo `(L − 1)³`. -/
def trivialMod : AddSubgroup RL where
  carrier := {y | PowerSeries.map (Ideal.Quotient.mk idealCube)
    ((lineMonomial (Multiplicative ℕ)).totalSeries y) = 1}
  zero_mem' := by simp [totalSeries_zero]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [totalSeries_add, map_mul, ha, hb, one_mul]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    have := congrArg (PowerSeries.map (Ideal.Quotient.mk idealCube))
      ((lineMonomial (Multiplicative ℕ)).totalSeries_neg_mul a)
    rwa [map_mul, ha, mul_one, map_one] at this

theorem mem_trivialMod_iff (y : RL) : y ∈ trivialMod ↔ PowerSeries.map
    (Ideal.Quotient.mk idealCube) ((lineMonomial (Multiplicative ℕ)).totalSeries y) = 1 :=
  Iff.rfl

theorem mul_cube_mem (m : Multiplicative ℕ) : of ℤ _ m * (L - 1) ^ 3 ∈ trivialMod := by
  set Λ := lineMonomial (Multiplicative ℕ)
  set π := Ideal.Quotient.mk idealCube
  let ℓ : ℕ → RL := fun j => of ℤ _ m * L ^ j
  have hline : ∀ j, PowerSeries.map π (Λ.totalSeries (ℓ j)) =
      1 + (C (π L)) ^ j * (C (π (of ℤ _ m)) * X) := fun j => by
    have hℓ : ℓ j = of ℤ _ (m * Multiplicative.ofAdd j) := by
      simp only [ℓ, map_mul, of_ofAdd]
    rw [hℓ, totalSeries_lineMonomial_of, ← hℓ]
    simp only [ℓ, map_add, map_one, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X]
    ring
  have hU : (C (π L) - 1) ^ 3 = (0 : (RL ⧸ idealCube)⟦X⟧) := by
    have h0 : π ((L - 1) ^ 3) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [← map_one C, ← map_sub, ← map_pow, ← map_one π, ← map_sub, ← map_pow, h0, map_zero]
  set A := ℓ 3 + 3 • ℓ 1
  set B := 3 • ℓ 2 + ℓ 0
  have hsplit : of ℤ _ m * (L - 1) ^ 3 = A - B := by
    simp only [A, B, ℓ, nsmul_eq_mul]
    ring
  have hAB : PowerSeries.map π (Λ.totalSeries A) = PowerSeries.map π (Λ.totalSeries B) := by
    simp only [A, B, totalSeries_add, totalSeries_nsmul, map_mul, map_pow, hline]
    linear_combination (C (π (of ℤ _ m)) * X - (C (π (of ℤ _ m)) * X) ^ 3 * C (π L) ^ 3) * hU
  rw [mem_trivialMod_iff, hsplit]
  have hunit : IsUnit (PowerSeries.map π (Λ.totalSeries B)) := (Λ.isUnit_totalSeries B).map _
  refine hunit.mul_right_cancel ?_
  rw [one_mul, ← map_mul, ← totalSeries_add, sub_add_cancel, hAB]

theorem mem_trivialMod {y : RL} (hy : y ∈ idealCube) : y ∈ trivialMod := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  clear hy
  have hr : r ∈ AddSubgroup.closure (Set.range (of ℤ (Multiplicative ℕ))) := by
    rw [addSubgroupClosure_range_of]
    exact AddSubgroup.mem_top r
  induction hr using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨m, rfl⟩ := ha
    exact mul_cube_mem m
  | zero => simp
  | add a b _ _ ha hb =>
    rw [add_mul]
    exact add_mem ha hb
  | neg a _ ha =>
    rw [neg_mul]
    exact neg_mem ha

/-- **`(L − 1)³` generates a λ-ideal** of TauCeti's line-monomial `ℤ[L]`. -/
theorem isLambdaIdeal_cube : (lineMonomial (Multiplicative ℕ)).IsLambdaIdeal idealCube := by
  intro n hn y hy
  have h := congrArg (PowerSeries.coeff n) ((mem_trivialMod_iff y).1 (mem_trivialMod hy))
  rw [PowerSeries.coeff_map, coeff_totalSeries, PowerSeries.coeff_one] at h
  simp only [hn, ↓reduceIte] at h
  exact Ideal.Quotient.eq_zero_iff_mem.1 h

/-! ## `K(ℂP²)` -/

/-- **`K(ℂP²) = ℤ[L]/((L − 1)³)`.** -/
abbrev K : Type := RL ⧸ idealCube

/-- Its pre-λ structure: the quotient of TauCeti's line-monomial structure. -/
def lam : PreLambdaStructure K := (lineMonomial _).quotient idealCube isLambdaIdeal_cube

/-- The quotient map, a morphism of pre-λ structures. -/
def quot : PreLambdaHom (lineMonomial (Multiplicative ℕ)) lam :=
  (lineMonomial _).quotientMk idealCube isLambdaIdeal_cube

/-- The class of the tautological line bundle. -/
def u : K := Ideal.Quotient.mk idealCube L

/-- `x = L − 1`, the generator of `K̃(ℂP²)`. -/
def x : K := u - 1

theorem u_eq : u = 1 + x := by
  rw [x]
  ring

theorem x_cube : x ^ 3 = 0 := by
  rw [x, u, ← map_one (Ideal.Quotient.mk idealCube), ← map_sub, ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

/-- `K(ℂP²)` is line-generated by the classes of `Lᵐ`. -/
theorem isLineGenerating_K :
    IsLineGenerating lam (Set.range fun m => Ideal.Quotient.mk idealCube (of ℤ _ m)) where
  closure_eq := by
    rw [eq_top_iff]
    rintro z -
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hy : y ∈ AddSubgroup.closure (Set.range (of ℤ (Multiplicative ℕ))) := by
      rw [addSubgroupClosure_range_of]
      exact AddSubgroup.mem_top y
    induction hy using AddSubgroup.closure_induction with
    | mem a ha =>
      obtain ⟨m, rfl⟩ := ha
      exact AddSubgroup.subset_closure ⟨m, rfl⟩
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add]
      exact add_mem ha hb
    | neg a _ ha =>
      rw [map_neg]
      exact neg_mem ha
  isLine := by
    rintro _ ⟨m, rfl⟩
    exact quot.map_isLine (isLine_lineMonomial_of m)
  mul_mem := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a * b, by beta_reduce; rw [map_mul, map_mul]⟩

theorem isLine_u_pow (n : ℕ) : lam.IsLine (u ^ n) :=
  isLineGenerating_K.isLine _ ⟨Multiplicative.ofAdd n, by beta_reduce; rw [of_ofAdd, map_pow]; rfl⟩

theorem isLine_one : lam.IsLine 1 := by
  simpa using isLine_u_pow 0

theorem adams_u {k : ℕ} (hk : k ≠ 0) : lam.adams k u = u ^ k := by
  simpa using (isLine_u_pow 1).adams_eq_pow hk

/-- **`ψᵏψˡ = ψᵏˡ` on `K(ℂP²)`.** -/
theorem adams_adams {k l : ℕ} (hk : k ≠ 0) (hl : l ≠ 0) (z : K) :
    lam.adams k (lam.adams l z) = lam.adams (k * l) z :=
  isLineGenerating_K.adams_adams hk hl z

/-- **`ψᵏ` is a ring endomorphism of `K(ℂP²)`.** -/
def adamsRingHom {k : ℕ} (hk : k ≠ 0) : K →+* K :=
  isLineGenerating_K.adamsRingHom isLine_one hk

/-- `(1 + y)ᵏ = 1 + k y + C(k, 2) y²` when `y³ = 0`. -/
theorem one_add_pow_of_cube {A : Type*} [CommRing A] {y : A} (hy : y ^ 3 = 0) (k : ℕ) :
    (1 + y) ^ k = 1 + (k : A) * y + (k.choose 2 : A) * y ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast
    linear_combination (k.choose 2 : A) * hy

/-- **`ψᵏ x = k x + C(k, 2) x²`**, from `ψᵏ L = Lᵏ` (TauCeti: lines). -/
theorem adams_x {k : ℕ} (hk : k ≠ 0) : lam.adams k x = (k : K) * x + (k.choose 2 : K) * x ^ 2 := by
  have h1 : lam.adams k 1 = 1 := by rw [isLine_one.adams_eq_pow hk, one_pow]
  have hx : lam.adams k x = u ^ k - 1 := by
    rw [x, map_sub, adams_u hk, h1]
  rw [hx, u_eq, one_add_pow_of_cube x_cube]
  ring

/-- **`ψᵏ x² = k² x²`.** -/
theorem adams_x_sq {k : ℕ} (hk : k ≠ 0) : lam.adams k (x ^ 2) = (k : K) ^ 2 * x ^ 2 := by
  rw [pow_two, isLineGenerating_K.adams_mul hk, adams_x hk]
  linear_combination (2 * (k : K) * (k.choose 2 : K) + (k.choose 2 : K) ^ 2 * x) * x_cube

/-- **`λ² x = −x`.** -/
theorem lambda_two_x : lam.lambda 2 x = -x := by
  have hu : lam.IsLine u := by simpa using isLine_u_pow 1
  rw [x, sub_eq_add_neg, lam.lambda_add,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => lam.lambda i u * lam.lambda j (-1))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    lambda_zero, lambda_one, isLine_one.lambda_neg, hu.lambda_eq_zero (le_refl 2)]
  norm_num
  ring

/-- **The congruence `ψ² x ≡ x² (mod 2)`** is TauCeti's `adams_two`, `ψ² = x² − 2λ²`, valid in
every pre-λ ring. Here `ψ² x − x² = 2 x`: the Hopf invariant of `ℂP²` is `1`. -/
theorem adams_two_x : lam.adams 2 x - x ^ 2 = -(2 * lam.lambda 2 x) ∧
    lam.adams 2 x - x ^ 2 = 2 * x := by
  refine ⟨by rw [adams_two]; ring, ?_⟩
  rw [adams_two, lambda_two_x]
  ring

/-! ## The basis `1, x, x²`, read off by a matrix representation -/

/-- The nilpotent shift `N`, `N³ = 0`. -/
def N : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 0, 0, 1; 0, 0, 0]

theorem N_cube : N ^ 3 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

/-- `L ↦ 1 + N` on `ℤ[L]`. -/
def φ : RL →ₐ[ℤ] Matrix (Fin 3) (Fin 3) ℤ :=
  MonoidAlgebra.lift ℤ (Matrix (Fin 3) (Fin 3) ℤ) (Multiplicative ℕ) (powersHom _ (1 + N))

theorem φ_L : φ L = 1 + N := by
  rw [φ, L, MonoidAlgebra.lift_of]
  simp

/-- The matrix representation of `K(ℂP²)`: `L ↦ 1 + N`. -/
def toMat : K →+* Matrix (Fin 3) (Fin 3) ℤ :=
  Ideal.Quotient.lift idealCube φ.toRingHom fun a ha => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [map_mul, map_pow, map_sub, φ_L, N_cube]

theorem toMat_x : toMat x = N := by
  simp [toMat, x, u, φ_L]

theorem toMat_combo (a b c : ℤ) :
    toMat (a • 1 + b • x + c • x ^ 2) = !![a, b, c; 0, a, b; 0, 0, a] := by
  rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_one, map_pow, toMat_x]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N, pow_two, Matrix.intCast_apply]

/-- Every class is `a + b x + c x²`. -/
theorem exists_combo (z : K) : ∃ a b c : ℤ, z = a • 1 + b • x + c • x ^ 2 := by
  induction isLineGenerating_K.mem_closure z using AddSubgroup.closure_induction with
  | mem w hw =>
    obtain ⟨m, rfl⟩ := hw
    refine ⟨1, (m.toAdd : ℤ), (m.toAdd.choose 2 : ℤ), ?_⟩
    have hm : Ideal.Quotient.mk idealCube (of ℤ (Multiplicative ℕ) m) = u ^ m.toAdd := by
      rw [← ofAdd_toAdd m, of_ofAdd, map_pow, toAdd_ofAdd]
      rfl
    beta_reduce
    rw [hm, u_eq, one_add_pow_of_cube x_cube]
    simp only [one_smul, zsmul_eq_mul, Int.cast_natCast]
  | zero => exact ⟨0, 0, 0, by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨a, b, c, rfl⟩ := hz
    obtain ⟨a', b', c', rfl⟩ := hw
    exact ⟨a + a', b + b', c + c', by simp only [add_smul]; abel⟩
  | neg z _ hz =>
    obtain ⟨a, b, c, rfl⟩ := hz
    exact ⟨-a, -b, -c, by simp only [neg_smul]; abel⟩

/-- The coefficients are unique. -/
theorem combo_inj {a b c a' b' c' : ℤ}
    (h : a • (1 : K) + b • x + c • x ^ 2 = a' • 1 + b' • x + c' • x ^ 2) :
    a = a' ∧ b = b' ∧ c = c' := by
  have h' := congrArg toMat h
  rw [toMat_combo, toMat_combo] at h'
  exact ⟨by simpa using congrFun (congrFun h' 0) 0, by simpa using congrFun (congrFun h' 0) 1,
    by simpa using congrFun (congrFun h' 0) 2⟩

theorem linearIndependent_pows : LinearIndependent ℤ fun i : Fin 3 => x ^ (i : ℕ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one] at hg
  have := combo_inj (a' := 0) (b' := 0) (c' := 0) (hg.trans (by simp))
  intro i
  fin_cases i
  · exact this.1
  · exact this.2.1
  · exact this.2.2

/-- **`K(ℂP²)` is free on `1, x, x²`.** -/
def basisK : Module.Basis (Fin 3) ℤ K :=
  Module.Basis.mk linearIndependent_pows <| by
    rintro z -
    obtain ⟨a, b, c, rfl⟩ := exists_combo z
    refine add_mem (add_mem ?_ ?_) ?_ <;> refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩

theorem basisK_apply (i : Fin 3) : basisK i = x ^ (i : ℕ) := by
  rw [basisK, Module.Basis.mk_apply]

/-! ## `K̃(ℂP²)` is the two-cell ψ-ring of weight 1 -/

/-- The augmentation (rank), `L ↦ 1`. -/
def aug : K →+* ℤ :=
  Ideal.Quotient.lift idealCube
    (MonoidAlgebra.lift ℤ ℤ (Multiplicative ℕ) 1).toRingHom fun a ha => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      simp [L, map_mul, map_pow, map_sub]

theorem aug_x : aug x = 0 := by
  simp [aug, x, u, L]

/-- `TwoCell 1 → K(ℂP²)`, `a x + c y ↦ a x + c x²`. -/
def e : TwoCell 1 →+ K where
  toFun v := TwoCell.xc v • x + TwoCell.yc v • x ^ 2
  map_zero' := by simp
  map_add' v w := by
    simp only [TwoCell.xc_add, TwoCell.yc_add, add_smul]
    abel

theorem e_apply (v : TwoCell 1) : e v = TwoCell.xc v • x + TwoCell.yc v • x ^ 2 := rfl

theorem e_injective : Function.Injective e := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h := combo_inj (a := 0) (b := TwoCell.xc v) (c := TwoCell.yc v) (a' := 0) (b' := 0)
    (c' := 0) (by rw [zero_smul, zero_add, ← e_apply, hv]; simp)
  exact TwoCell.ext h.2.1 h.2.2

/-- **Multiplicative**: `x · x = x²` matches `x² = 1 · y`. -/
theorem e_mul (v w : TwoCell 1) : e (v * w) = e v * e w := by
  simp only [e_apply, TwoCell.xc_mul, TwoCell.yc_mul, zsmul_eq_mul, Int.cast_zero, zero_mul,
    zero_add, one_mul, Int.cast_mul]
  linear_combination
    (-((TwoCell.xc v : K) * TwoCell.yc w + TwoCell.yc v * TwoCell.xc w) -
      TwoCell.yc v * TwoCell.yc w * x) * x_cube

/-- **The image is the augmentation ideal** `K̃(ℂP²)`. -/
theorem mem_range_e_iff (z : K) : z ∈ e.range ↔ aug z = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    simp [e_apply, aug_x]
  · intro hz
    obtain ⟨a, b, c, rfl⟩ := exists_combo z
    have ha : a = 0 := by simpa [aug_x] using hz
    exact ⟨TwoCell.mk b c, by simp [e_apply, ha]⟩

/-- **TauCeti's `ψᵏ` restricts to the two-cell operation** `TwoCell.psi 1 k (gen 1 k)`. -/
theorem adams_e {k : ℕ} (hk : k ≠ 0) (v : TwoCell 1) :
    lam.adams k (e v) = e (TwoCell.psi 1 (k : ℤ) (gen 1 k) v) := by
  rw [e_apply, e_apply, map_add, map_zsmul, map_zsmul, adams_x hk, adams_x_sq hk]
  simp only [TwoCell.xc_psi, TwoCell.yc_psi, gen_one, zsmul_eq_mul, pow_one]
  push_cast
  ring

/-- **The cocycle law for `C(k, 2)` from the λ-ring**: `ψᵏψˡ = ψᵏˡ` on `K(ℂP²)`, restricted to
`K̃(ℂP²)`, is `HopfEInvariant.IsPsiCocycle 1 (gen 1)`. -/
theorem isPsiCocycle_gen_one_of_lambda : IsPsiCocycle 1 (gen 1) := by
  refine TwoCell.isPsiCocycle_of_comp (h := 1) fun k l hk hl =>
    AddMonoidHom.ext fun v => e_injective ?_
  rw [AddMonoidHom.comp_apply, ← adams_e (k := k) (by omega), ← adams_e (k := l) (by omega),
    ← adams_e (k := k * l) (mul_ne_zero (by omega) (by omega)), adams_adams (by omega) (by omega)]

end

end TauTrack.S73.ComplexProjectiveK
