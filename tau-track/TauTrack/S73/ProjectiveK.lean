import TauTrack.S73.ComplexProjectiveK
import Mathlib.RingTheory.AdjoinRoot

/-!
# `K(ℂPⁿ)` for every `n`, and `K(ℍP²)` inside `K(ℂP⁵)`

S73 (`docs/S73-PLAN.md` §8.11), proposal (A‴) of §8.10.

* **Twisting by a line** (`IsLineGenerating.totalSeries_mul`). In a line-generated pre-λ ring,
  multiplying by a generating line `ℓ` rescales the variable of the total operation:
  `λ_t(ℓ z) = λ_{ℓt}(z)`.
* **`(ℓ − 1)ᴺ` generates a λ-ideal** (`isLambdaIdeal_span_mul`, `isLambdaIdeal_span_pow`). If
  `I` is a λ-ideal then so is `(ℓ − 1) I`. Write `y = (ℓ − 1) z` with `z ∈ I`. Then
  `λ_t(y) λ_t(z) = λ_{ℓt}(z)`, and `λ_{ℓt}(z) ≡ λ_t(z)` modulo `(ℓ − 1) I`, because each
  coefficient changes by `(ℓᵏ − 1) λᵏ z`. Induction on `N` from `I = ⊤` gives every power.
  This replaces the cube identity `ComplexProjectiveK.key_identity` of §8.10.
* **`K(ℂPⁿ) = ℤ[L]/((L − 1)^{n+1})`** (`KP`, `lam`) for every `n`, with TauCeti's quotient
  pre-λ structure. It is line-generated, so `ψᵏ` is a ring endomorphism with `ψᵏψˡ = ψᵏˡ`.
  For `x = L − 1`: `ψᵏ x = (1 + x)ᵏ − 1` (`adams_x`), `ψᵏ xʲ = kʲ xʲ + x^{j+1}(…)`
  (`adams_x_pow_triangular`: the Adams eigenvalue `kʲ` on the `2j`-cell), and
  `λ^{i+1} x = (−1)ⁱ x` (`lambda_succ_x`).
* **`1, x, …, xⁿ` is a basis** (`basisP`). It comes from a ring isomorphism with
  `ℤ[X]/(X^{n+1})` (`equivAdj`), sending `L ↦ 1 + X`, and Mathlib's power basis
  `AdjoinRoot.powerBasis'` of a monic polynomial.
* **`K(ℍP²)` inside `K(ℂP⁵)`.** In `K(ℂP⁵)` the line `L` has inverse
  `L⁻¹ = 1 − x + x² − x³ + x⁴ − x⁵` (`uInv`). The inverse is again a line (`isLine_uInv`), by
  twisting. The class `y = L + L⁻¹ − 2` satisfies `y³ = 0` (`y_cube`), and:
  - `ψᵏ y = k² y + gen 2 k · y²` with `gen 2 k = k²(k² − 1)/12` (`adams_y`). The proof is the
    Chebyshev recursion `L^{k+2} + L^{−k−2} = (L + L⁻¹)(L^{k+1} + L^{−k−1}) − (Lᵏ + L⁻ᵏ)`
    (`pow_add_pow_of_mul_eq_one`).
  - `λ^{i+1} y = (−1)ⁱ (i + 1) y` (`lambda_succ_y`), since `λ_t(y) = 1 + y t/(1 + t)²`. So
    every `λʲ y` lies in `ℤ y`. TauCeti's `adams_two` gives `ψ² y − y² = 4 y`
    (`adams_two_y`).
  - `TwoCell 1` embeds by `a x + c y ↦ a y + c y²` (`eH`, `eH_injective`, `eH_mul`), and
    TauCeti's `ψᵏ` restricts to `TwoCell.psi 2 k (gen 2 k)` (`adams_eH`). The `r = 2` witness of
    `HopfEInvariant.adamsAtiyah_hypotheses_iff` is therefore TauCeti's Adams operations on
    `K(ℂP⁵)`. Its cocycle law follows from `ψᵏψˡ = ψᵏˡ` (`isPsiCocycle_gen_two_of_lambda`).

Classical: Atiyah, *K-theory* (1967), `K(ℂPⁿ)`; Adams, *Vector fields on spheres* (1962), and
Adams–Atiyah, *K-theory and the Hopf invariant* (1966), for `ψᵏ` on `ℂPⁿ` and `ℍP²`. Topologically,
the pullback along `ℂP⁵ → ℍP²` sends the quaternionic line bundle to `L ⊕ L⁻¹` `[memory]`. That
map is not formalised here; `ℤ[y] ⊂ K(ℂP⁵)` is its algebraic image. TauCeti supplies pre-λ
structures, line-monomial structures, λ-ideals, quotients and Adams operations.
-/

namespace TauTrack.S73.ProjectiveK

open TauCeti PreLambdaStructure PowerSeries MonoidAlgebra
open TauTrack.S73.HopfEInvariant
open TauTrack.S73.ComplexProjectiveK (IsLineGenerating RL L of_ofAdd isLineGenerating_lineMonomial)

noncomputable section

/-! ## Twisting by a line, and powers of `ℓ − 1` -/

section Twist

variable {R : Type*} [CommRing R] {Λ : PreLambdaStructure R} {s : Set R}

/-- **`λ_t(ℓ z) = λ_{ℓt}(z)`** for a generating line `ℓ`. -/
theorem _root_.TauTrack.S73.ComplexProjectiveK.IsLineGenerating.totalSeries_mul
    (h : IsLineGenerating Λ s) {ℓ : R} (hℓ : ℓ ∈ s) (z : R) :
    Λ.totalSeries (ℓ * z) = rescale ℓ (Λ.totalSeries z) := by
  induction h.mem_closure z using AddSubgroup.closure_induction with
  | mem a ha =>
    rw [(h.isLine _ (h.mul_mem ℓ hℓ a ha)).totalSeries_eq, (h.isLine a ha).totalSeries_eq]
    ext n
    rcases n with _ | _ | n <;> simp [coeff_one, coeff_C_mul, coeff_X, mul_comm]
  | zero => rw [mul_zero, totalSeries_zero, map_one]
  | add a b _ _ ha hb => rw [mul_add, totalSeries_add, totalSeries_add, ha, hb, map_mul]
  | neg a _ ha =>
    rw [mul_neg]
    apply (Λ.isUnit_totalSeries (ℓ * a)).mul_left_inj.1
    rw [totalSeries_neg_mul, ha, ← map_mul, totalSeries_neg_mul, map_one]

/-- `ℓ` is a unit and a generating line: its inverse is a line. -/
theorem _root_.TauTrack.S73.ComplexProjectiveK.IsLineGenerating.isLine_inv
    (h : IsLineGenerating Λ s) (h1 : Λ.IsLine 1) {ℓ ℓ' : R} (hℓ : ℓ ∈ s) (hinv : ℓ * ℓ' = 1) :
    Λ.IsLine ℓ' := by
  have ht := h.totalSeries_mul hℓ ℓ'
  rw [hinv, h1.totalSeries_eq] at ht
  have ht' := congrArg (rescale ℓ') ht
  rw [rescale_rescale, hinv, rescale_one, RingHom.id_apply] at ht'
  rw [isLine_iff_totalSeries, ← ht']
  simp only [map_one, one_mul, map_add, rescale_X]

variable {ℓ : R}

/-- **If `I` is a λ-ideal, so is `(ℓ − 1) I`**, when multiplying by `ℓ` rescales `λ_t`. -/
theorem isLambdaIdeal_span_mul
    (htw : ∀ z, Λ.totalSeries (ℓ * z) = rescale ℓ (Λ.totalSeries z)) {I : Ideal R}
    (hI : Λ.IsLambdaIdeal I) : Λ.IsLambdaIdeal (Ideal.span {ℓ - 1} * I) := by
  intro n hn y hy
  obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 hy
  set J := Ideal.span {ℓ - 1} * I
  set π := Ideal.Quotient.mk J
  -- `λ_{ℓt}(z) ≡ λ_t(z)`: the `k`-th coefficients differ by `(ℓᵏ − 1) λᵏ z ∈ (ℓ − 1) I`
  have hres : PowerSeries.map π (rescale ℓ (Λ.totalSeries z)) =
      PowerSeries.map π (Λ.totalSeries z) := by
    ext k
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_rescale, coeff_totalSeries]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [Ideal.Quotient.eq]
      obtain ⟨c, hc⟩ := sub_one_dvd_pow_sub_one ℓ k
      have hsplit : ℓ ^ k * Λ.lambda k z - Λ.lambda k z = (ℓ - 1) * (c * Λ.lambda k z) := by
        rw [← mul_assoc, ← hc]
        ring
      rw [hsplit]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
        (I.mul_mem_left c (hI hk.ne' z hz))
  have hsum : Λ.totalSeries ((ℓ - 1) * z) * Λ.totalSeries z = rescale ℓ (Λ.totalSeries z) := by
    rw [← totalSeries_add, ← htw]
    congr 1
    ring
  have hone : PowerSeries.map π (Λ.totalSeries ((ℓ - 1) * z)) = 1 := by
    have hu : IsUnit (PowerSeries.map π (Λ.totalSeries z)) := (Λ.isUnit_totalSeries z).map _
    apply hu.mul_left_inj.1
    rw [← map_mul, hsum, hres, one_mul]
  have h := congrArg (PowerSeries.coeff n) hone
  rw [PowerSeries.coeff_map, coeff_totalSeries, PowerSeries.coeff_one] at h
  simp only [hn, ↓reduceIte] at h
  exact Ideal.Quotient.eq_zero_iff_mem.1 h

/-- **`(ℓ − 1)ᴺ` generates a λ-ideal** for every `N`. -/
theorem isLambdaIdeal_span_pow
    (htw : ∀ z, Λ.totalSeries (ℓ * z) = rescale ℓ (Λ.totalSeries z)) (N : ℕ) :
    Λ.IsLambdaIdeal (Ideal.span {(ℓ - 1) ^ N}) := by
  induction N with
  | zero =>
    rw [pow_zero, Ideal.span_singleton_one]
    exact Λ.isLambdaIdeal_top
  | succ N ih =>
    rw [pow_succ', ← Ideal.span_singleton_mul_span_singleton]
    exact isLambdaIdeal_span_mul htw ih

/-- A line-generated structure descends to the quotient by a λ-ideal. -/
theorem _root_.TauTrack.S73.ComplexProjectiveK.IsLineGenerating.quotient
    (h : IsLineGenerating Λ s) {I : Ideal R} (hI : Λ.IsLambdaIdeal I) :
    IsLineGenerating (Λ.quotient I hI) (Ideal.Quotient.mk I '' s) where
  closure_eq := by
    rw [eq_top_iff]
    rintro z -
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction h.mem_closure y using AddSubgroup.closure_induction with
    | mem a ha => exact AddSubgroup.subset_closure ⟨a, ha, rfl⟩
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add]
      exact add_mem ha hb
    | neg a _ ha =>
      rw [map_neg]
      exact neg_mem ha
  isLine := by
    rintro _ ⟨a, ha, rfl⟩
    exact (Λ.quotientMk I hI).map_isLine (h.isLine a ha)
  mul_mem := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a * b, h.mul_mem a ha b hb, map_mul _ _ _⟩

end Twist

/-! ## `K(ℂPⁿ) = ℤ[L]/((L − 1)^{n+1})` -/

/-- Multiplying by `L` rescales TauCeti's line-monomial total operation. -/
theorem totalSeries_L_mul (z : RL) : (lineMonomial (Multiplicative ℕ)).totalSeries (L * z) =
    rescale L ((lineMonomial (Multiplicative ℕ)).totalSeries z) :=
  (isLineGenerating_lineMonomial _).totalSeries_mul ⟨Multiplicative.ofAdd 1, rfl⟩ z

/-- The ideal `((L − 1)^{n+1})`. -/
def idealP (n : ℕ) : Ideal RL := Ideal.span {(L - 1) ^ (n + 1)}

/-- **`(L − 1)^{n+1}` generates a λ-ideal** of TauCeti's line-monomial `ℤ[L]`, for every `n`. -/
theorem isLambdaIdeal_P (n : ℕ) :
    (lineMonomial (Multiplicative ℕ)).IsLambdaIdeal (idealP n) :=
  isLambdaIdeal_span_pow totalSeries_L_mul (n + 1)

/-- **`K(ℂPⁿ) = ℤ[L]/((L − 1)^{n+1})`.** -/
abbrev KP (n : ℕ) : Type := RL ⧸ idealP n

variable {n : ℕ}

/-- Its pre-λ structure: the quotient of TauCeti's line-monomial structure. -/
def lam (n : ℕ) : PreLambdaStructure (KP n) :=
  (lineMonomial _).quotient (idealP n) (isLambdaIdeal_P n)

/-- The class of the tautological line bundle. -/
def u (n : ℕ) : KP n := Ideal.Quotient.mk (idealP n) L

/-- `x = L − 1`, the generator of `K̃(ℂPⁿ)`. -/
def x (n : ℕ) : KP n := u n - 1

theorem u_eq : u n = 1 + x n := by
  rw [x]
  ring

theorem x_pow_succ : x n ^ (n + 1) = 0 := by
  rw [x, u, ← map_one (Ideal.Quotient.mk (idealP n)), ← map_sub, ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

theorem mk_of (m : Multiplicative ℕ) :
    Ideal.Quotient.mk (idealP n) (of ℤ _ m) = u n ^ (Multiplicative.toAdd m) := by
  rw [← ofAdd_toAdd m, of_ofAdd, map_pow, toAdd_ofAdd]
  rfl

/-- `K(ℂPⁿ)` is line-generated by the classes of `Lᵐ`. -/
theorem isLineGenerating_KP (n : ℕ) :
    IsLineGenerating (lam n)
      (Ideal.Quotient.mk (idealP n) '' Set.range (of ℤ (Multiplicative ℕ))) :=
  (isLineGenerating_lineMonomial _).quotient (isLambdaIdeal_P n)

theorem u_mem : u n ∈ Ideal.Quotient.mk (idealP n) '' Set.range (of ℤ (Multiplicative ℕ)) :=
  ⟨L, ⟨Multiplicative.ofAdd 1, rfl⟩, rfl⟩

theorem isLine_u_pow (m : ℕ) : (lam n).IsLine (u n ^ m) :=
  (isLineGenerating_KP n).isLine _
    ⟨L ^ m, ⟨Multiplicative.ofAdd m, of_ofAdd m⟩, by rw [map_pow]; rfl⟩

theorem isLine_one : (lam n).IsLine 1 := by
  simpa using isLine_u_pow (n := n) 0

theorem adams_u {k : ℕ} (hk : k ≠ 0) : (lam n).adams k (u n) = u n ^ k := by
  simpa using (isLine_u_pow (n := n) 1).adams_eq_pow hk

/-- **`ψᵏψˡ = ψᵏˡ` on `K(ℂPⁿ)`.** -/
theorem adams_adams {k l : ℕ} (hk : k ≠ 0) (hl : l ≠ 0) (z : KP n) :
    (lam n).adams k ((lam n).adams l z) = (lam n).adams (k * l) z :=
  (isLineGenerating_KP n).adams_adams hk hl z

/-- **`ψᵏ` is a ring endomorphism of `K(ℂPⁿ)`.** -/
def adamsRingHom (n : ℕ) {k : ℕ} (hk : k ≠ 0) : KP n →+* KP n :=
  (isLineGenerating_KP n).adamsRingHom isLine_one hk

@[simp]
theorem adamsRingHom_apply {k : ℕ} (hk : k ≠ 0) (z : KP n) :
    adamsRingHom n hk z = (lam n).adams k z := rfl

/-- **`ψᵏ x = (1 + x)ᵏ − 1`**, from `ψᵏ L = Lᵏ`. -/
theorem adams_x {k : ℕ} (hk : k ≠ 0) : (lam n).adams k (x n) = (1 + x n) ^ k - 1 := by
  have hx : (lam n).adams k (x n) = u n ^ k - 1 := by
    rw [← adamsRingHom_apply hk, x, map_sub, map_one, adamsRingHom_apply, adams_u hk]
  rw [hx, u_eq]

theorem adams_x_pow {k : ℕ} (hk : k ≠ 0) (j : ℕ) :
    (lam n).adams k (x n ^ j) = ((1 + x n) ^ k - 1) ^ j := by
  rw [← adamsRingHom_apply hk, map_pow, adamsRingHom_apply, adams_x hk]

/-- `(1 + a)ᵏ = 1 + k a + a² w` for some `w`. -/
theorem one_add_pow_eq {A : Type*} [CommRing A] (a : A) (k : ℕ) :
    ∃ w, (1 + a) ^ k = 1 + (k : A) * a + a ^ 2 * w := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨k + w + a * w, by rw [pow_succ, hw]; push_cast; ring⟩

/-- **`ψᵏ` is triangular**: `ψᵏ xʲ = kʲ xʲ + x^{j+1} w`. The diagonal entry `kʲ` is the Adams
eigenvalue on the `2j`-cell of `ℂPⁿ`. -/
theorem adams_x_pow_triangular {k : ℕ} (hk : k ≠ 0) (j : ℕ) :
    ∃ w, (lam n).adams k (x n ^ j) = (k : KP n) ^ j * x n ^ j + x n ^ (j + 1) * w := by
  obtain ⟨w₁, hw₁⟩ := one_add_pow_eq (x n) k
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow ((k : KP n) + x n * w₁) (k : KP n) j
  refine ⟨w₁ * c, ?_⟩
  have hfac : (1 + x n) ^ k - 1 = x n * ((k : KP n) + x n * w₁) := by
    rw [hw₁]
    ring
  rw [adams_x_pow hk, hfac, mul_pow, ← sub_add_cancel (((k : KP n) + x n * w₁) ^ j)
    ((k : KP n) ^ j), hc]
  ring

/-- **`λ^{i+1} x = (−1)ⁱ x`**: `λ_t(x) = (1 + L t)/(1 + t)`. -/
theorem lambda_succ_x (i : ℕ) : (lam n).lambda (i + 1) (x n) = (-1) ^ i * x n := by
  have hu : (lam n).IsLine (u n) := by simpa using isLine_u_pow (n := n) 1
  rw [← coeff_totalSeries, x, sub_eq_add_neg, totalSeries_add, hu.totalSeries_eq,
    isLine_one.totalSeries_neg, add_mul, one_mul, map_add, mul_assoc, coeff_C_mul,
    coeff_succ_X_mul, coeff_mk, coeff_mk]
  ring

/-! ## The basis `1, x, …, xⁿ`, from `ℤ[X]/(X^{n+1})` -/

/-- `X^{n+1}` over `ℤ`. -/
abbrev g (n : ℕ) : Polynomial ℤ := Polynomial.X ^ (n + 1)

theorem g_monic (n : ℕ) : (g n).Monic := Polynomial.monic_X_pow _

theorem root_pow_succ : AdjoinRoot.root (g n) ^ (n + 1) = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow]
  exact AdjoinRoot.mk_self

/-- `L ↦ 1 + X` on `ℤ[L]`. -/
def toAdjAux (n : ℕ) : RL →ₐ[ℤ] AdjoinRoot (g n) :=
  MonoidAlgebra.lift ℤ (AdjoinRoot (g n)) (Multiplicative ℕ)
    (powersHom _ (1 + AdjoinRoot.root (g n)))

theorem toAdjAux_L : toAdjAux n L = 1 + AdjoinRoot.root (g n) := by
  rw [toAdjAux, L, MonoidAlgebra.lift_of]
  simp

/-- `K(ℂPⁿ) → ℤ[X]/(X^{n+1})`, `L ↦ 1 + X`. -/
def toAdj (n : ℕ) : KP n →+* AdjoinRoot (g n) :=
  Ideal.Quotient.lift (idealP n) (toAdjAux n).toRingHom fun a ha => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [map_mul, map_pow, map_sub, toAdjAux_L, root_pow_succ]

/-- `ℤ[X]/(X^{n+1}) → K(ℂPⁿ)`, `X ↦ x`. -/
def ofAdj (n : ℕ) : AdjoinRoot (g n) →+* KP n :=
  AdjoinRoot.lift (Int.castRingHom _) (x n) (by simp [x_pow_succ])

theorem toAdj_u : toAdj n (u n) = 1 + AdjoinRoot.root (g n) := by
  rw [u, toAdj, Ideal.Quotient.lift_mk]
  exact toAdjAux_L

theorem toAdj_x : toAdj n (x n) = AdjoinRoot.root (g n) := by
  rw [x, map_sub, map_one, toAdj_u]
  ring

theorem ofAdj_root : ofAdj n (AdjoinRoot.root (g n)) = x n :=
  AdjoinRoot.lift_root _

theorem ofAdj_toAdj (z : KP n) : ofAdj n (toAdj n z) = z := by
  induction (isLineGenerating_KP n).mem_closure z using AddSubgroup.closure_induction with
  | mem w hw =>
    obtain ⟨_, ⟨m, rfl⟩, rfl⟩ := hw
    rw [mk_of, map_pow, map_pow, toAdj_u, map_add, map_one, ofAdj_root, ← u_eq]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | neg a _ ha => rw [map_neg, map_neg, ha]

theorem toAdj_ofAdj (w : AdjoinRoot (g n)) : toAdj n (ofAdj n w) = w := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective w
  rw [ofAdj, AdjoinRoot.lift_mk, Polynomial.hom_eval₂, toAdj_x, ← AdjoinRoot.aeval_eq,
    Polynomial.aeval_def]
  congr 1
  exact Subsingleton.elim _ _

/-- **`K(ℂPⁿ) ≅ ℤ[X]/(X^{n+1})`**, `x ↦ X`. -/
def equivAdj (n : ℕ) : KP n ≃+* AdjoinRoot (g n) :=
  RingEquiv.ofRingHom (toAdj n) (ofAdj n) (RingHom.ext fun w => toAdj_ofAdj w)
    (RingHom.ext fun z => ofAdj_toAdj z)

/-- **`K(ℂPⁿ)` is free on `1, x, …, xⁿ`.** -/
def basisP (n : ℕ) : Module.Basis (Fin (n + 1)) ℤ (KP n) :=
  ((AdjoinRoot.powerBasis' (g_monic n)).basis.reindex
    (finCongr (Polynomial.natDegree_X_pow (n + 1)))).map
      (equivAdj n).symm.toAddEquiv.toIntLinearEquiv

theorem basisP_apply (i : Fin (n + 1)) : basisP n i = x n ^ (i : ℕ) := by
  rw [basisP, Module.Basis.map_apply, Module.Basis.reindex_apply, PowerBasis.coe_basis]
  change ofAdj n (AdjoinRoot.root (g n) ^ _) = _
  rw [map_pow, ofAdj_root]
  rfl

theorem coord_x_pow (j : Fin (n + 1)) {i : ℕ} (hi : i < n + 1) :
    (basisP n).coord j (x n ^ i) = if i = (j : ℕ) then 1 else 0 := by
  have h := basisP_apply (n := n) ⟨i, hi⟩
  rw [Fin.val_mk] at h
  rw [← h, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp only [Fin.ext_iff]

/-! ## `K(ℍP²)` inside `K(ℂP⁵)` -/

/-- **`L⁻¹ = 1 − x + x² − x³ + x⁴ − x⁵`** in `K(ℂP⁵)`. -/
def uInv : KP 5 := 1 - x 5 + x 5 ^ 2 - x 5 ^ 3 + x 5 ^ 4 - x 5 ^ 5

theorem u_mul_uInv : u 5 * uInv = 1 := by
  rw [uInv, u_eq]
  linear_combination (-1 : KP 5) * x_pow_succ (n := 5)

/-- **`L⁻¹` is a line**, by twisting: `λ_t(L · L⁻¹) = λ_{Lt}(L⁻¹)`. -/
theorem isLine_uInv : (lam 5).IsLine uInv :=
  (isLineGenerating_KP 5).isLine_inv isLine_one u_mem u_mul_uInv

/-- **`y = L + L⁻¹ − 2`**, the class pulled back from `ℍP²`. -/
def y : KP 5 := u 5 + uInv - 2

theorem y_eq : y = x 5 ^ 2 - x 5 ^ 3 + x 5 ^ 4 - x 5 ^ 5 := by
  rw [y, uInv, u_eq]
  ring

theorem y_sq_eq : y ^ 2 = x 5 ^ 4 - x 5 ^ 5 - x 5 ^ 5 := by
  rw [y_eq]
  linear_combination (3 - 4 * x 5 + 3 * x 5 ^ 2 - 2 * x 5 ^ 3 + x 5 ^ 4) * x_pow_succ (n := 5)

theorem y_cube : y ^ 3 = 0 := by
  rw [y_eq]
  linear_combination (1 - x 5 + x 5 ^ 2 - x 5 ^ 3) ^ 3 * x_pow_succ (n := 5)

/-- `gen 2 (k + 2) = 2 gen 2 (k + 1) − gen 2 k + (k + 1)²`: the second difference of
`k²(k² − 1)/12` is `k²`. -/
theorem gen_two_rec (k : ℕ) :
    gen 2 (k + 2) = 2 * gen 2 (k + 1) - gen 2 k + ((k : ℤ) + 1) ^ 2 := by
  have h0 := mul_gen (r := 2) (Or.inr (Or.inl rfl)) k
  have h1 := mul_gen (r := 2) (Or.inr (Or.inl rfl)) (k + 1)
  have h2 := mul_gen (r := 2) (Or.inr (Or.inl rfl)) (k + 2)
  rw [show m 2 = 12 by norm_num [m]] at h0 h1 h2
  push_cast at h0 h1 h2
  refine mul_left_cancel₀ (show (12 : ℤ) ≠ 0 by norm_num) ?_
  linear_combination h2 - 2 * h1 + h0

/-- **The Chebyshev recursion.** If `a b = 1`, `y = a + b − 2` and `y³ = 0`, then
`aᵏ + bᵏ = 2 + k² y + gen 2 k · y²`. -/
theorem pow_add_pow_of_mul_eq_one {A : Type*} [CommRing A] {a b z : A} (hab : a * b = 1)
    (hz : z = a + b - 2) (hz3 : z ^ 3 = 0) (k : ℕ) :
    a ^ k + b ^ k = 2 + (k : A) ^ 2 * z + (gen 2 k : A) * z ^ 2 := by
  induction k using Nat.twoStepInduction with
  | zero =>
    have : gen 2 0 = 0 := by simp [gen]
    simp [this]
    norm_num
  | one =>
    have : gen 2 1 = 0 := by simp [gen]
    simp [this, hz]
  | more k ih0 ih1 =>
    have hrec : a ^ (k + 2) + b ^ (k + 2) =
        (a + b) * (a ^ (k + 1) + b ^ (k + 1)) - (a ^ k + b ^ k) := by
      linear_combination (-(a ^ k + b ^ k)) * hab
    have hab' : a + b = z + 2 := by
      rw [hz]
      ring
    rw [hrec, ih0, ih1, hab', gen_two_rec]
    push_cast
    linear_combination (gen 2 (k + 1) : A) * hz3

theorem adams_uInv {k : ℕ} (hk : k ≠ 0) : (lam 5).adams k uInv = uInv ^ k :=
  isLine_uInv.adams_eq_pow hk

/-- **`ψᵏ y = k² y + gen 2 k · y²`**, with `gen 2 k = k²(k² − 1)/12`. -/
theorem adams_y {k : ℕ} (hk : k ≠ 0) :
    (lam 5).adams k y = (k : KP 5) ^ 2 * y + (gen 2 k : KP 5) * y ^ 2 := by
  have h : (lam 5).adams k y = u 5 ^ k + uInv ^ k - 2 := by
    rw [← adamsRingHom_apply hk, y, map_sub, map_add, map_ofNat, adamsRingHom_apply,
      adamsRingHom_apply, adams_u hk, adams_uInv hk]
  rw [h, pow_add_pow_of_mul_eq_one (z := y) u_mul_uInv rfl y_cube k]
  ring

/-- **`ψᵏ y² = k⁴ y²`.** -/
theorem adams_y_sq {k : ℕ} (hk : k ≠ 0) : (lam 5).adams k (y ^ 2) = (k : KP 5) ^ 4 * y ^ 2 := by
  rw [← adamsRingHom_apply hk, map_pow, adamsRingHom_apply, adams_y hk]
  linear_combination (2 * (k : KP 5) ^ 2 * (gen 2 k : KP 5) + (gen 2 k : KP 5) ^ 2 * y) * y_cube

/-- `λ_t(−2) = (1 + t)⁻² = ∑ (−1)ⁱ (i + 1) tⁱ`. -/
theorem totalSeries_neg_two :
    (lam 5).totalSeries (-2) = PowerSeries.mk fun i => (-1) ^ i * ((i : KP 5) + 1) := by
  rw [show (-2 : KP 5) = -1 + -1 by norm_num, totalSeries_add, isLine_one.totalSeries_neg]
  ext i
  rw [PowerSeries.coeff_mul, coeff_mk]
  simp only [coeff_mk]
  rw [Finset.sum_congr rfl (g := fun _ => (-1 : KP 5) ^ i) fun p hp => by
    rw [← pow_add, Finset.mem_antidiagonal.1 hp]]
  rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  push_cast
  ring

/-- **`λ_t(y) = 1 + y t/(1 + t)²`.** -/
theorem totalSeries_y :
    (lam 5).totalSeries y = 1 + C y * X * (lam 5).totalSeries (-2) := by
  set T := (lam 5).totalSeries (-2)
  have hu : (lam 5).IsLine (u 5) := by simpa using isLine_u_pow (n := 5) 1
  have hT2 : (lam 5).totalSeries 2 = (1 + X) ^ 2 := by
    rw [show (2 : KP 5) = 1 + 1 by norm_num, totalSeries_add, isLine_one.totalSeries_eq,
      map_one, one_mul, ← pow_two]
  have h2 : (1 + X) ^ 2 * T = 1 := by
    rw [← hT2, mul_comm]
    exact (lam 5).totalSeries_neg_mul 2
  have hC1 : (C (u 5) : (KP 5)⟦X⟧) * C uInv = 1 := by
    rw [← map_mul, u_mul_uInv, map_one]
  have hCy : (C y : (KP 5)⟦X⟧) = C (u 5) + C uInv - 2 := by
    rw [y, map_sub, map_add, map_ofNat]
  rw [y, sub_eq_add_neg, totalSeries_add, totalSeries_add, hu.totalSeries_eq,
    isLine_uInv.totalSeries_eq, ← sub_eq_add_neg, ← y]
  linear_combination (X ^ 2 * T) * hC1 + h2 - (X * T) * hCy

/-- **`λ^{i+1} y = (−1)ⁱ (i + 1) y`**: every `λʲ y` lies in `ℤ y`. -/
theorem lambda_succ_y (i : ℕ) : (lam 5).lambda (i + 1) y = (-1) ^ i * ((i : KP 5) + 1) * y := by
  rw [← coeff_totalSeries, totalSeries_y, map_add, coeff_one, mul_assoc, coeff_C_mul,
    coeff_succ_X_mul, totalSeries_neg_two, coeff_mk]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, zero_add]
  ring

/-- **`ψ² y − y² = −2 λ² y = 4 y`**: TauCeti's `adams_two`. So `ψ² y ≡ y² (mod 2)`, and the
two-cell ring below has Hopf invariant `1`. -/
theorem adams_two_y : (lam 5).adams 2 y - y ^ 2 = -(2 * (lam 5).lambda 2 y) ∧
    (lam 5).adams 2 y - y ^ 2 = 4 * y := by
  refine ⟨by rw [adams_two]; ring, ?_⟩
  have h2 : (lam 5).lambda 2 y = (-1) ^ 1 * (((1 : ℕ) : KP 5) + 1) * y := lambda_succ_y 1
  rw [adams_two, h2]
  push_cast
  ring

/-! ## `K̃(ℍP²)` is the two-cell ψ-ring of weight 2 -/

/-- `TwoCell 1 → K(ℂP⁵)`, `a x + c y ↦ a y + c y²`. -/
def eH : TwoCell 1 →+ KP 5 where
  toFun v := TwoCell.xc v • y + TwoCell.yc v • y ^ 2
  map_zero' := by simp
  map_add' v w := by
    simp only [TwoCell.xc_add, TwoCell.yc_add, add_smul]
    abel

theorem eH_apply (v : TwoCell 1) : eH v = TwoCell.xc v • y + TwoCell.yc v • y ^ 2 := rfl

theorem eH_injective : Function.Injective eH := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hsum : ∑ i, (![0, 0, TwoCell.xc v, -TwoCell.xc v, TwoCell.xc v + TwoCell.yc v,
      -TwoCell.xc v - 2 * TwoCell.yc v] : Fin 6 → ℤ) i • basisP 5 i = 0 := by
    rw [← hv, eH_apply, y_sq_eq, y_eq, Fin.sum_univ_six]
    simp only [basisP_apply, zsmul_eq_mul]
    simp
    ring
  have h := Fintype.linearIndependent_iff.1 (basisP 5).linearIndependent _ hsum
  have h2 := h 2
  have h4 := h 4
  simp at h2 h4
  exact TwoCell.ext h2 (by rw [h2] at h4; simpa using h4)

/-- **Multiplicative**: `y · y = y²` matches `x² = 1 · y` in `TwoCell 1`. -/
theorem eH_mul (v w : TwoCell 1) : eH (v * w) = eH v * eH w := by
  simp only [eH_apply, TwoCell.xc_mul, TwoCell.yc_mul, zsmul_eq_mul, Int.cast_zero, zero_mul,
    zero_add, one_mul, Int.cast_mul]
  linear_combination
    (-((TwoCell.xc v : KP 5) * TwoCell.yc w + TwoCell.yc v * TwoCell.xc w) -
      TwoCell.yc v * TwoCell.yc w * y) * y_cube

/-- **TauCeti's `ψᵏ` restricts to the two-cell operation** `TwoCell.psi 2 k (gen 2 k)`. -/
theorem adams_eH {k : ℕ} (hk : k ≠ 0) (v : TwoCell 1) :
    (lam 5).adams k (eH v) = eH (TwoCell.psi 2 (k : ℤ) (gen 2 k) v) := by
  rw [eH_apply, eH_apply, map_add, map_zsmul, map_zsmul, adams_y hk, adams_y_sq hk]
  simp only [TwoCell.xc_psi, TwoCell.yc_psi, zsmul_eq_mul]
  push_cast
  ring

/-- **The cocycle law for `k²(k² − 1)/12` from the λ-ring**: `ψᵏψˡ = ψᵏˡ` on `K(ℂP⁵)`,
restricted to `ℤ y + ℤ y²`, is `HopfEInvariant.IsPsiCocycle 2 (gen 2)`. -/
theorem isPsiCocycle_gen_two_of_lambda : IsPsiCocycle 2 (gen 2) := by
  refine TwoCell.isPsiCocycle_of_comp (h := 1) fun k l hk hl =>
    AddMonoidHom.ext fun v => eH_injective ?_
  rw [AddMonoidHom.comp_apply, ← adams_eH (k := k) (by omega), ← adams_eH (k := l) (by omega),
    ← adams_eH (k := k * l) (mul_ne_zero (by omega) (by omega)), adams_adams (by omega) (by omega)]

end

end TauTrack.S73.ProjectiveK
