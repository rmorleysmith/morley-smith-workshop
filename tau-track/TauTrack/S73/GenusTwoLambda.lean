import TauTrack.S73.LambdaH2
import TauTrack.S41.SymplecticOrthogonal
import TauTrack.S69.LocalRankin

/-!
# Genus two through `λ²`: `Sp(4)` against `SO(5)` in the line-monomial λ-ring

S73-PLAN §8.14. An abelian surface (or a genus-two Siegel eigenform) has four Frobenius
eigenvalues on `H¹` in two symplectic pairs, `aa′ = bb′ = q`; in the λ-ring `ℤ[S]` of
`LambdaH2` they form `V = V₁ + V₂`, `V₁ = [a] + [a′]`, `V₂ = [b] + [b′]` (`spinor`). Everything
below is λ-ring algebra of this class, read through `ε : ℤ[S] → S` as Euler factors.

**The λ-ring of `V`.**
* `lambda_two_add`: in any pre-λ-ring, `λ²(x + y) = λ²x + xy + λ²y`.
* `lambda_two_spinor`: **`λ²V = [q] + W`**, `W = [q] + V₁V₂` (`standard`): the symplectic form
  splits off `Λ²` of the 4 and leaves the 5 of `SO(5)`.
* `lambda_three_spinor`, `lambda_four_spinor`, `lambda_spinor_of_five_le`: `λ³V = [q]V`,
  `λ⁴V = [q²]`, `λᵏV = 0` for `k ≥ 5`. The first is the self-duality `V ≅ V^∨ ⊗ ν` of a symplectic
  similitude representation; the second says the determinant is `ν²`.
* `lambda_two_standard`: **`λ²W = [q](V² − λ²V)`**, i.e. `Λ²(5) = ν ⊗ Sym²(4)`: the adjoint
  representations of `so(5)` and `sp(4)` agree (the coincidence `B₂ = C₂`).
* `standard_eq_spinor`, `lambda_four_standard`, `lambda_five_standard`,
  `lambda_standard_of_six_le`: the four eigenvalues `ab, a′b′, ab′, a′b` of `V₁V₂` pair off with
  products `q²`, so `λ⁴W = [q³]W` (`W ≅ W^∨ ⊗ ν²`, orthogonal), `λ⁵W = [q⁵]`, and `W` has rank five.
* `lambda_succ_add_of_isLine`: adding a line, `λᵏ⁺¹(l + y) = λᵏ⁺¹y + l·λᵏy`.

**Euler factors.**
* `eulerFactor_spinor_eq`: `ε λ_{−X}(V) = 1 − a₁X + a₂X² − q a₁X³ + q²X⁴` (the spinor factor).
* `eulerFactor_standard_eq`: **the standard factor is a polynomial in the spinor
  coefficients**, `ε λ_{−X}(W) = (1 − qX)(1 − (a₂ − 2q)X + (q(a₁² − 2a₂) + 2q²)X²
  − q²(a₂ − 2q)X³ + q⁴X⁴)`.
* `sigma`, `wittSeries_sigma`, `sigma_eq_map_toWitt`: `[s] ↦ [s]_W` is a **ring map
  `ℤ[S] → W(S)`**, and it is `ε` applied to TauCeti's `λ_t` (`toWitt` of `LambdaWitt`); so
  `eulerFactor_mul`: the Euler factor of a product of classes is the Witt product, and
  `eulerFactor_pair_mul` (through `wittSeries_rankinSelberg`) and `eulerFactor_pair_mul_eq` (S69's
  `satake_product`) give the local Rankin–Selberg factor of `V₁V₂`.
* `eulerFactor_standard_eq_mul`: `ε λ_{−X}(W) = (1 − qX) · RS(V₁ × V₂)`. For a Yoshida lift
  (`V₁ = V_f`, `V₂ = V_g`) this is `L(st) = ζ · L(f × g)`.
* `eulerFactor_of_mul`: `ε λ_{−X}([r]z)(X) = ε λ_{−X}(z)(rX)`; `eulerFactor_standard_sk`: for a
  Saito–Kurokawa lift (`V₁ = [p^{k−1}] + [p^{k−2}]`, `V₂ = V_f`) the standard factor is
  `(1 − qX) L_p(f, p^{k−1}X) L_p(f, p^{k−2}X)`.
* `eulerFactor_lambda_two_spinor_eq`: for `E × E′`, `ε λ_{−X}(H²) = (1 − qX)² · RS(V₁ × V₂)`.
* `H2_eq_genus_two`: P2's `H²(E × E)` is the case `V₁ = V₂ = H¹(E)`.

**Plücker coordinates (S41).**
* `wedge2_diagonal`, `sum_of_wedge2_diagonal`, `trace_wedge2_diagonal`: for diagonal `g`, S41's
  `Λ²g` is diagonal and its class of eigenvalues is `λ²` of that of `g`.
* `transpose_mul_J4_mul_diagonal`: `diag(d)` is a symplectic similitude with multiplier `q` for
  S41's `J4` iff `d₀d₂ = d₁d₃ = q`: the hypotheses above describe the maximal torus of `GSp(4)`.
* `wedge2_diagonal_mulVec_omega`: on that torus `Λ²g` acts on S41's `ω` by `q`: `ω` spans the line
  `[q]` that `lambda_two_spinor` splits off.

The decomposition `Λ²(4) = 1 ⊕ 5` and `B₂ = C₂` are classical (É. Cartan); the spinor factor of
genus-two eigenforms is Andrianov's (1974), and the standard factor in terms of the Satake
parameters is classical. DeepMind's formal-papers library has the matrix version
(`NumberTheory.Automorphic.ExteriorStdPol4`: `twistedExterior2Poly_eq_mul_standardEulerPoly`,
`yoshida_standard_poly_factorization`, `boecherer_schmidt_standard_poly_eq`, citing
Böcherer–Schmidt); the λ-ring and Witt-vector route here is ours.
-/

open PowerSeries TauCeti TauCeti.PreLambdaStructure
open MonoidAlgebra (of single of_apply)
open TauTrack.CauchyDirichlet TauTrack.S73.LambdaWitt TauTrack.S73.LambdaH2

namespace TauTrack.S73.GenusTwoLambda

/-! ## `λ²` of a sum -/

section PreLambda

variable {R : Type*} [CommRing R] (L : PreLambdaStructure R)

/-- **`λ²(x + y) = λ²x + xy + λ²y`**. -/
theorem lambda_two_add (x y : R) :
    L.lambda 2 (x + y) = L.lambda 2 x + x * y + L.lambda 2 y := by
  rw [L.lambda_add, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => L.lambda i x * L.lambda j y)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, L.lambda_zero, L.lambda_one]
  norm_num
  ring

/-- **Adding a line**: `λᵏ⁺¹(l + y) = λᵏ⁺¹y + l·λᵏy`. -/
theorem lambda_succ_add_of_isLine {l : R} (h : L.IsLine l) (y : R) (k : ℕ) :
    L.lambda (k + 1) (l + y) = L.lambda (k + 1) y + l * L.lambda k y := by
  rw [← L.coeff_totalSeries, L.totalSeries_add, h.totalSeries_eq, add_mul, one_mul, map_add,
    mul_assoc, coeff_C_mul, coeff_succ_X_mul, L.coeff_totalSeries, L.coeff_totalSeries]

end PreLambda

/-! ## The four eigenvalues of an abelian surface -/

section Spinor

variable {S : Type*} [CommRing S]

theorem lambda_of_of_two_le (s : S) {k : ℕ} (hk : 2 ≤ k) :
    (lineMonomial S).lambda k (of ℤ S s) = 0 :=
  (isLine_lineMonomial_of s).lambda_eq_zero hk

@[simp] theorem lambda_two_of (s : S) : (lineMonomial S).lambda 2 (of ℤ S s) = 0 :=
  lambda_of_of_two_le s le_rfl

/-- A pair of eigenvalues has `λᵏ = 0` for `k ≥ 3`. -/
theorem lambda_pair_of_three_le (a a' : S) {k : ℕ} (hk : 3 ≤ k) :
    (lineMonomial S).lambda k (of ℤ S a + of ℤ S a') = 0 := by
  rw [(lineMonomial S).lambda_add]
  refine Finset.sum_eq_zero fun ij hij => ?_
  replace hij := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rcases le_or_gt 2 ij.1 with h | h
  · rw [lambda_of_of_two_le a h, zero_mul]
  · rw [lambda_of_of_two_le a' (by omega), mul_zero]

/-- `H¹` of an abelian surface: two symplectic pairs of eigenvalues, `V = V₁ + V₂`. -/
noncomputable def spinor (a a' b b' : S) : MonoidAlgebra ℤ S :=
  (of ℤ S a + of ℤ S a') + (of ℤ S b + of ℤ S b')

/-- The five-dimensional piece `W = [q] + V₁V₂` of `λ²V`. -/
noncomputable def standard (q a a' b b' : S) : MonoidAlgebra ℤ S :=
  of ℤ S q + (of ℤ S a + of ℤ S a') * (of ℤ S b + of ℤ S b')

variable {q a a' b b' : S}

/-- **`λ²V = [q] + W`**: `Λ²` of the 4 of `Sp(4)` is the line of the symplectic form plus the 5
of `SO(5)`. -/
theorem lambda_two_spinor (ha : a * a' = q) (hb : b * b' = q) :
    (lineMonomial S).lambda 2 (spinor a a' b b') = of ℤ S q + standard q a a' b b' := by
  rw [spinor, lambda_two_add, lambda_two_E, lambda_two_E, ha, hb, standard]
  abel

/-- **`λ³V = [q]V`**: `V ≅ V^∨ ⊗ ν`, the self-duality of a symplectic similitude representation. -/
theorem lambda_three_spinor (ha : a * a' = q) (hb : b * b' = q) :
    (lineMonomial S).lambda 3 (spinor a a' b b') = of ℤ S q * spinor a a' b b' := by
  have h1 := lambda_pair_of_three_le a a' (le_refl 3)
  have h2 := lambda_pair_of_three_le b b' (le_refl 3)
  rw [spinor, (lineMonomial S).lambda_add, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (lineMonomial S).lambda i (of ℤ S a + of ℤ S a') *
      (lineMonomial S).lambda j (of ℤ S b + of ℤ S b'))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, Nat.sub_zero,
    Nat.sub_self]
  rw [h1, h2, lambda_two_E, lambda_two_E, ha, hb, (lineMonomial S).lambda_zero,
    (lineMonomial S).lambda_one, (lineMonomial S).lambda_one]
  ring

/-- **`λ⁴V = [q²]`**: the determinant of a symplectic similitude is `ν²`. -/
theorem lambda_four_spinor (ha : a * a' = q) (hb : b * b' = q) :
    (lineMonomial S).lambda 4 (spinor a a' b b') = of ℤ S (q ^ 2) := by
  have h3 := lambda_pair_of_three_le a a' (le_refl 3)
  have h3' := lambda_pair_of_three_le b b' (le_refl 3)
  have h4 := lambda_pair_of_three_le a a' (by norm_num : 3 ≤ 4)
  have h4' := lambda_pair_of_three_le b b' (by norm_num : 3 ≤ 4)
  rw [spinor, (lineMonomial S).lambda_add, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (lineMonomial S).lambda i (of ℤ S a + of ℤ S a') *
      (lineMonomial S).lambda j (of ℤ S b + of ℤ S b'))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, Nat.sub_zero,
    Nat.sub_self]
  rw [h3, h3', h4, h4', lambda_two_E, lambda_two_E, ha, hb, map_pow]
  ring

/-- **`V` has rank four**: `λᵏV = 0` for `k ≥ 5`. -/
theorem lambda_spinor_of_five_le (a a' b b' : S) {k : ℕ} (hk : 5 ≤ k) :
    (lineMonomial S).lambda k (spinor a a' b b') = 0 := by
  rw [spinor, (lineMonomial S).lambda_add]
  refine Finset.sum_eq_zero fun ij hij => ?_
  replace hij := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rcases le_or_gt 3 ij.1 with h | h
  · rw [lambda_pair_of_three_le a a' h, zero_mul]
  · rw [lambda_pair_of_three_le b b' (by omega), mul_zero]

theorem standard_eq (q a a' b b' : S) :
    standard q a a' b b' =
      of ℤ S q + of ℤ S (a * b) + of ℤ S (a * b') + of ℤ S (a' * b) + of ℤ S (a' * b') := by
  rw [standard, map_mul, map_mul, map_mul, map_mul]
  ring

/-- **`λ²W = [q](V² − λ²V)`**, i.e. `Λ²(5) = ν ⊗ Sym²(4)`: the adjoint representations of
`so(5)` and `sp(4)` coincide (`B₂ = C₂`). -/
theorem lambda_two_standard (ha : a * a' = q) (hb : b * b' = q) :
    (lineMonomial S).lambda 2 (standard q a a' b b') =
      of ℤ S q * (spinor a a' b b' ^ 2 - (lineMonomial S).lambda 2 (spinor a a' b b')) := by
  rw [lambda_two_spinor ha hb, standard_eq]
  simp only [lambda_two_add, lambda_two_of, spinor]
  subst ha
  have hB : of ℤ S b * of ℤ S b' = of ℤ S a * of ℤ S a' := by
    rw [← map_mul, ← map_mul, hb]
  simp only [map_mul]
  linear_combination (of ℤ S a ^ 2 + of ℤ S a' ^ 2) * hB

/-- The four eigenvalues of `V₁V₂` pair off with products `q²`: `W = [q] + V′` with `V′` of the
shape of `spinor`. -/
theorem standard_eq_spinor (q a a' b b' : S) :
    standard q a a' b b' = of ℤ S q + spinor (a * b) (a' * b') (a * b') (a' * b) := by
  rw [standard_eq, spinor]
  abel

theorem mul_pairs_eq_sq (ha : a * a' = q) (hb : b * b' = q) :
    a * b * (a' * b') = q ^ 2 ∧ a * b' * (a' * b) = q ^ 2 :=
  ⟨by rw [show a * b * (a' * b') = a * a' * (b * b') by ring, ha, hb, sq],
    by rw [show a * b' * (a' * b) = a * a' * (b * b') by ring, ha, hb, sq]⟩

/-- **`λ⁴W = [q³]W`**: `W ≅ W^∨ ⊗ ν²`, an orthogonal similitude representation. -/
theorem lambda_four_standard (ha : a * a' = q) (hb : b * b' = q) :
    (lineMonomial S).lambda 4 (standard q a a' b b') = of ℤ S (q ^ 3) * standard q a a' b b' := by
  obtain ⟨h1, h2⟩ := mul_pairs_eq_sq ha hb
  rw [standard_eq_spinor, lambda_succ_add_of_isLine _ (isLine_lineMonomial_of q),
    lambda_four_spinor h1 h2, lambda_three_spinor h1 h2]
  simp only [map_pow]
  ring

/-- **`λ⁵W = [q⁵]`**: the determinant of `W` is `ν⁵`. -/
theorem lambda_five_standard (ha : a * a' = q) (hb : b * b' = q) :
    (lineMonomial S).lambda 5 (standard q a a' b b') = of ℤ S (q ^ 5) := by
  obtain ⟨h1, h2⟩ := mul_pairs_eq_sq ha hb
  rw [standard_eq_spinor, lambda_succ_add_of_isLine _ (isLine_lineMonomial_of q),
    lambda_spinor_of_five_le _ _ _ _ le_rfl, lambda_four_spinor h1 h2]
  simp only [map_pow]
  ring

/-- **`W` has rank five**: `λᵏW = 0` for `k ≥ 6`. -/
theorem lambda_standard_of_six_le (q a a' b b' : S) {k : ℕ} (hk : 6 ≤ k) :
    (lineMonomial S).lambda k (standard q a a' b b') = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [standard_eq_spinor, lambda_succ_add_of_isLine _ (isLine_lineMonomial_of q),
    lambda_spinor_of_five_le _ _ _ _ (by omega), lambda_spinor_of_five_le _ _ _ _ (by omega),
    mul_zero, add_zero]

end Spinor

/-! ## Euler factors -/

section Euler

variable {S : Type*} [CommRing S] {q a a' b b' : S}

theorem eulerFactor_spinor (a a' b b' : S) :
    eulerFactor (spinor a a' b b') =
      (1 - C a * X) * (1 - C a' * X) * ((1 - C b * X) * (1 - C b' * X)) := by
  rw [spinor, eulerFactor_add, eulerFactor_add, eulerFactor_add, eulerFactor_of, eulerFactor_of,
    eulerFactor_of, eulerFactor_of]

/-- **The spinor factor**: `ε λ_{−X}(V) = 1 − a₁X + a₂X² − q a₁X³ + q²X⁴`, with
`a₁ = a + a′ + b + b′` and `a₂ = 2q + (a + a′)(b + b′)`. -/
theorem eulerFactor_spinor_eq (ha : a * a' = q) (hb : b * b' = q) :
    eulerFactor (spinor a a' b b') =
      1 - C (a + a' + b + b') * X + C (2 * q + (a + a') * (b + b')) * X ^ 2 -
        C (q * (a + a' + b + b')) * X ^ 3 + C (q ^ 2) * X ^ 4 := by
  rw [eulerFactor_spinor]
  subst ha
  have hB : C b * C b' = C a * C a' := by rw [← map_mul, ← map_mul, hb]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  linear_combination X ^ 2 * (1 - C a * X) * (1 - C a' * X) * hB

/-- The Euler factor of a product of classes is a product over pairs. -/
theorem eulerFactor_standard (q a a' b b' : S) :
    eulerFactor (standard q a a' b b') =
      (1 - C q * X) * ((1 - C (a * b) * X) * (1 - C (a * b') * X) * (1 - C (a' * b) * X) *
        (1 - C (a' * b') * X)) := by
  rw [standard_eq, eulerFactor_add, eulerFactor_add, eulerFactor_add, eulerFactor_add,
    eulerFactor_of, eulerFactor_of, eulerFactor_of, eulerFactor_of, eulerFactor_of]
  ring

/-- **The standard factor in the spinor coefficients**:
`ε λ_{−X}(W) = (1 − qX)(1 − (a₂ − 2q)X + (q(a₁² − 2a₂) + 2q²)X² − q²(a₂ − 2q)X³ + q⁴X⁴)`. -/
theorem eulerFactor_standard_eq (ha : a * a' = q) (hb : b * b' = q) {a₁ a₂ : S}
    (h₁ : a + a' + b + b' = a₁) (h₂ : 2 * q + (a + a') * (b + b') = a₂) :
    eulerFactor (standard q a a' b b') =
      (1 - C q * X) * (1 - C (a₂ - 2 * q) * X + C (q * (a₁ ^ 2 - 2 * a₂) + 2 * q ^ 2) * X ^ 2 -
        C (q ^ 2 * (a₂ - 2 * q)) * X ^ 3 + C (q ^ 4) * X ^ 4) := by
  rw [eulerFactor_standard]
  subst h₁ h₂ ha
  have hB : C b * C b' = C a * C a' := by rw [← map_mul, ← map_mul, hb]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  linear_combination X ^ 2 * (1 - C a * C a' * X) *
    (X ^ 2 * C a ^ 3 * C a' ^ 3 + X ^ 2 * C a ^ 2 * C a' ^ 2 * C b * C b' -
      X * C a ^ 2 * C a' * C b - X * C a ^ 2 * C a' * C b' - X * C a * C a' ^ 2 * C b -
      X * C a * C a' ^ 2 * C b' + C a ^ 2 + C a' ^ 2) * hB

/-- `ε λ_{−X}(λ²V) = (1 − qX) · ε λ_{−X}(W)`. -/
theorem eulerFactor_lambda_two_spinor (ha : a * a' = q) (hb : b * b' = q) :
    eulerFactor ((lineMonomial S).lambda 2 (spinor a a' b b')) =
      (1 - C q * X) * eulerFactor (standard q a a' b b') := by
  rw [lambda_two_spinor ha hb, eulerFactor_add, eulerFactor_of]

/-- **Twisting by a line rescales**: `ε λ_{−X}([r]z)(X) = ε λ_{−X}(z)(rX)`. -/
theorem eulerFactor_of_mul (r : S) (z : MonoidAlgebra ℤ S) :
    eulerFactor (of ℤ S r * z) = rescale r (eulerFactor z) := by
  refine eq_of_eq_on_of (F := fun z => eulerFactor (of ℤ S r * z))
    (G := fun z => rescale r (eulerFactor z)) ?_ ?_ ?_ ?_ ?_ z
  · intro z w
    simp only [mul_add, eulerFactor_add]
  · intro z w
    simp only [eulerFactor_add, map_mul]
  · intro z
    exact constantCoeff_eulerFactor _
  · intro z
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_eulerFactor]
  · intro s
    rw [← map_mul (of ℤ S), eulerFactor_of, eulerFactor_of]
    ext n
    rw [coeff_rescale]
    rcases n with _ | _ | n <;> simp [coeff_one, coeff_X, mul_comm]

/-- **Saito–Kurokawa**: with `V₁ = [r₁] + [r₂]` (`r₁ = p^{k−1}`, `r₂ = p^{k−2}`) and
`V₂ = [α] + [β]` the eigenvalues of `f`, the standard factor is
`(1 − qX) L_p(f, r₁X) L_p(f, r₂X)`. -/
theorem eulerFactor_standard_sk (q r₁ r₂ α β : S) :
    eulerFactor (standard q r₁ r₂ α β) =
      (1 - C q * X) * (rescale r₁ (eulerFactor (of ℤ S α + of ℤ S β)) *
        rescale r₂ (eulerFactor (of ℤ S α + of ℤ S β))) := by
  rw [standard, add_mul, eulerFactor_add, eulerFactor_add, eulerFactor_of, eulerFactor_of_mul,
    eulerFactor_of_mul]

/-- **P2 inside genus two**: `H²(E × E) = λ²(H¹ ⊕ H¹)` is `λ²V` for `V₁ = V₂ = [a] + [b]`, so
`H² = [ab] + W` with `W = [ab] + ([a] + [b])²`. -/
theorem H2_eq_genus_two (a b : S) : H2 a b = of ℤ S (a * b) + standard (a * b) a b a b := by
  have h := lambda_two_spinor (S := S) (a := a) (a' := b) (b := a) (b' := b) rfl rfl
  rwa [spinor, ← two_nsmul] at h

end Euler

/-! ## Euler factors of products are Witt products -/

section Witt

variable {S : Type*} [CommRing S] {q a a' b b' : S}

theorem teichmuller_one : teichmuller (1 : S) = 1 := by
  ext n
  rw [coeff_teichmuller]
  rcases eq_or_ne n 1 with rfl | hn
  · rw [Pi.single_eq_same, BigWittVector.coeff_one_one (by simp)]
  · rw [Pi.single_eq_of_ne hn, BigWittVector.coeff_one_of_ne_one hn]

/-- The Teichmüller map as a monoid map `S → W(S)`. -/
noncomputable def teichmullerHom : S →* BigWittVector ⊤ S where
  toFun := teichmuller
  map_one' := teichmuller_one
  map_mul' a b := (teichmuller_mul a b).symm

/-- **`σ : ℤ[S] → W(S)`, `[s] ↦ [s]_W`**, a ring map. -/
noncomputable def sigma : MonoidAlgebra ℤ S →+* BigWittVector ⊤ S :=
  (MonoidAlgebra.lift ℤ (BigWittVector ⊤ S) S teichmullerHom).toRingHom

@[simp] theorem sigma_of (s : S) : sigma (of ℤ S s) = teichmuller s := by
  simp [sigma, teichmullerHom]

/-- `σ` lands on the Euler factor: `wittSeries (σ z) = ε λ_{−X}(z)`. -/
theorem wittSeries_sigma (z : MonoidAlgebra ℤ S) : wittSeries (sigma z).coeff = eulerFactor z :=
  eq_of_eq_on_of (F := fun z => wittSeries (sigma z).coeff) (G := eulerFactor)
    (fun z w => by simp only [map_add, wittSeries_add]) eulerFactor_add
    (fun z => constantCoeff_wittSeries _) constantCoeff_eulerFactor
    (fun s => by rw [sigma_of, wittSeries_teichmuller, eulerFactor_of]) z

/-- **`ε ∘ λ_t` is a ring map**: `σ` is `ε` applied to TauCeti's `λ_t : ℤ[S] → W(ℤ[S])`. -/
theorem sigma_eq_map_toWitt (z : MonoidAlgebra ℤ S) :
    sigma z = BigWittVector.map (ev S) (toWitt (lineMonomial S) z) :=
  wittSeries_injective (by rw [wittSeries_sigma, wittSeries_map_toWitt])

theorem map_toWitt_mul (z w : MonoidAlgebra ℤ S) :
    BigWittVector.map (ev S) (toWitt (lineMonomial S) (z * w)) =
      BigWittVector.map (ev S) (toWitt (lineMonomial S) z) *
        BigWittVector.map (ev S) (toWitt (lineMonomial S) w) := by
  rw [← sigma_eq_map_toWitt, ← sigma_eq_map_toWitt, ← sigma_eq_map_toWitt, map_mul]

/-- **The Euler factor of a product is the Witt product.** -/
theorem eulerFactor_mul (z w : MonoidAlgebra ℤ S) :
    eulerFactor (z * w) = wittSeries (sigma z * sigma w).coeff := by
  rw [← map_mul, wittSeries_sigma]

/-- **Rankin–Selberg** through the Witt product (`wittSeries_rankinSelberg`). -/
theorem eulerFactor_pair_mul (a a' b b' : S) :
    eulerFactor ((of ℤ S a + of ℤ S a') * (of ℤ S b + of ℤ S b')) =
      (1 - C (a * b) * X) * (1 - C (a * b') * X) * (1 - C (a' * b) * X) *
        (1 - C (a' * b') * X) := by
  rw [eulerFactor_mul, map_add, map_add, sigma_of, sigma_of, sigma_of, sigma_of,
    wittSeries_rankinSelberg]

/-- **S69's local Rankin–Selberg factor** (`satake_product`) is `ε λ_{−X}(V₁V₂)`. -/
theorem eulerFactor_pair_mul_eq (a a' b b' : S) :
    eulerFactor ((of ℤ S a + of ℤ S a') * (of ℤ S b + of ℤ S b')) =
      1 - (C a + C a') * (C b + C b') * X +
        ((C a + C a') ^ 2 * (C b * C b') + (C b + C b') ^ 2 * (C a * C a') -
          2 * (C a * C a') * (C b * C b')) * X ^ 2 -
        (C a + C a') * (C b + C b') * (C a * C a') * (C b * C b') * X ^ 3 +
        (C a * C a') ^ 2 * (C b * C b') ^ 2 * X ^ 4 := by
  rw [eulerFactor_pair_mul, map_mul, map_mul, map_mul, map_mul]
  exact TauTrack.S69.satake_product _ _ _ _ _

/-- **Yoshida**: `ε λ_{−X}(W) = (1 − qX) · RS(V₁ × V₂)`. -/
theorem eulerFactor_standard_eq_mul (q a a' b b' : S) :
    eulerFactor (standard q a a' b b') =
      (1 - C q * X) * eulerFactor ((of ℤ S a + of ℤ S a') * (of ℤ S b + of ℤ S b')) := by
  rw [standard, eulerFactor_add, eulerFactor_of]

/-- **`H²` of `E × E′`**: `ε λ_{−X}(λ²V) = (1 − qX)² · RS(V₁ × V₂)`, two Tate lines and the
Rankin–Selberg factor (for `E_i × E_ρ`, S69's `L(P)`). -/
theorem eulerFactor_lambda_two_spinor_eq (ha : a * a' = q) (hb : b * b' = q) :
    eulerFactor ((lineMonomial S).lambda 2 (spinor a a' b b')) =
      (1 - C q * X) ^ 2 * eulerFactor ((of ℤ S a + of ℤ S a') * (of ℤ S b + of ℤ S b')) := by
  rw [eulerFactor_lambda_two_spinor ha hb, eulerFactor_standard_eq_mul]
  ring

end Witt

/-! ## Plücker coordinates: S41's `Λ²g` -/

section Plucker

open Matrix TauTrack.S41.Wedge

variable {R : Type*} [CommRing R]

/-- `Λ²` of a diagonal matrix is diagonal, with entries `dᵢdⱼ`, `i < j`. -/
theorem wedge2_diagonal (d : Fin 4 → R) :
    wedge2 (diagonal d) = diagonal fun p => d (pI p) * d (pJ p) := by
  ext p p'
  fin_cases p <;> fin_cases p' <;> simp [wedge2, pI, pJ, diagonal_apply]

/-- **The eigenvalue class of `Λ²g` is `λ²` of that of `g`** (`g` diagonal). -/
theorem sum_of_wedge2_diagonal (d : Fin 4 → R) :
    ∑ p, of ℤ R (wedge2 (diagonal d) p p) = (lineMonomial R).lambda 2 (∑ i, of ℤ R (d i)) := by
  rw [wedge2_diagonal, Fin.sum_univ_six, Fin.sum_univ_four]
  simp only [diagonal_apply_eq, lambda_two_add, lambda_two_of, map_mul]
  simp only [pI, pJ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem trace_wedge2_diagonal (d : Fin 4 → R) :
    trace (wedge2 (diagonal d)) = ev R ((lineMonomial R).lambda 2 (∑ i, of ℤ R (d i))) := by
  rw [← sum_of_wedge2_diagonal, map_sum]
  simp [trace]

/-- **The maximal torus of `GSp(4)`**: `diag(d)` is a symplectic similitude of multiplier `q` for
S41's `J4` iff `d₀d₂ = d₁d₃ = q`. -/
theorem transpose_mul_J4_mul_diagonal (d : Fin 4 → R) (q : R) :
    (diagonal d)ᵀ * J4 * diagonal d = q • J4 ↔ d 0 * d 2 = q ∧ d 1 * d 3 = q := by
  rw [diagonal_transpose]
  constructor
  · intro h
    have h1 := congrFun (congrFun h 2) 0
    have h2 := congrFun (congrFun h 3) 1
    simp [J4, diagonal_mul, mul_diagonal] at h1 h2
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨h1, h2⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J4, diagonal_mul, mul_diagonal] <;>
      first
        | linear_combination h1 | linear_combination -h1 | linear_combination h2

/-- **`ω` spans the line `[q]`**: on the torus of `GSp(4)`, `Λ²g ω = q ω`. -/
theorem wedge2_diagonal_mulVec_omega {d : Fin 4 → R} {q : R} (h02 : d 0 * d 2 = q)
    (h13 : d 1 * d 3 = q) : wedge2 (diagonal d) *ᵥ omega = q • omega := by
  ext p
  rw [wedge2_diagonal, mulVec_diagonal]
  fin_cases p <;> simp [omega, pI, pJ, h02, h13]

end Plucker

end TauTrack.S73.GenusTwoLambda
