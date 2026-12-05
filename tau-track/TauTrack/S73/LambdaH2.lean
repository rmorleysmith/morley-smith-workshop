import TauTrack.S73.LambdaWitt
import TauTrack.S62.GaloisTate

/-!
# `H² = λ²(H¹ ⊕ H¹)` and its descent, in the line-monomial λ-ring

S73-PLAN §8.12, proposals P2 and P3. Frobenius eigenvalues are lines of the line-monomial
λ-ring `ℤ[S]` (TauCeti's `lineMonomial`), and `ε : ℤ[S] → S`, `[s] ↦ s`, reads off numbers. For
a virtual sum `z` of eigenvalues, `ε(λ_{−X}(z)) = det(1 − Frob·X)` (`eulerFactor`).

**P2, `H²` of a product of two elliptic curves.**
* `lambda_hodge`: `λᵏ(n([a] + [b])) = Σ_{i+j=k} C(n,i) C(n,j) [aⁱbʲ]`. With `[a], [b]` the
  classes of `H^{1,0}`, `H^{0,1}` of an elliptic curve, these are the Hodge numbers
  `h^{i,j}(Eⁿ) = C(n,i) C(n,j)`; the Tate part `i = j` has multiplicity `C(n,i)²`.
* `lambda_two_E`: `λ²([a] + [b]) = [ab]`, `H²(E)` is the Tate class.
* `H2_eq`: `λ²(2([a] + [b])) = [a²] + [b²] + 4[ab]`, i.e. `H²(E × E) = φ² + φ̄² + 4 φφ̄`. The
  `4 = C(2,1)²` is the rank of `NS(E_i × E_i)`.
* `eulerFactor_H2_eq_h2CharPoly`: `ε(λ_{−X}(H²)) = h2CharPoly(α + β, αβ)`, S62's Künneth
  polynomial, now from the λ-ring.
* `bell_h2Fun_mul_eulerFactor`: at every odd prime `p`, with `α + β = a_p(E)` and `αβ = p`
  (`exists_add_mul_eq` gives them), the Bell series of S62's `h2Fun` is `1/ε(λ_{−X}(H²))`.
* `ev_adams_H2`: `ε(ψⁿ H²) = α²ⁿ + β²ⁿ + 4(αβ)ⁿ`, the trace of `Frobⁿ` on `H²`.

**P3, the swap and the descent from `ℚ(i)` to `ℚ`.**
* `eq_of_eq_on_of`: two families of Euler factors that turn sums into products agree on `ℤ[S]`
  once they agree on single eigenvalues. Proved through big Witt vectors (`LambdaWitt`).
* `teichmuller_add_teichmuller_neg`: `[a] + [−a] = V₂[a²]` in `W(S)`.
* `graeffe`: `ε λ_{−X}(z) · ε λ_{−X}([−1]z) = V₂ ε λ_{−X}(ψ² z)`, i.e.
  `det(1 − FX) det(1 + FX) = det(1 − F²X²)`, Graeffe's root-squaring (Dandelin 1826,
  Lobachevsky 1834, Graeffe 1837). At an inert prime `F = Frob_p`, `F² = Frob_{(p)}`, and
  `V₂` is induction from residue degree `2`: this is the local Artin formalism
  `L_p(ρ) L_p(ρ ⊗ χ₋₄) = L_{(p)}(ρ|_{G_K})`.
* `eulerFactor_twist`: twisting by `χ₋₄(p) = −1` is `X ↦ −X`.
* `H2_comm`: `H²(a, b) = H²(b, a)`; at a split prime the two primes `𝔭, 𝔭̄` carry the swapped
  parameters and the same factor.
* `lineMonomialMapDomain_H2`, `conj_H2`: a map of eigenvalues acts as a λ-ring map (TauCeti's
  `lineMonomialMapDomain`), and complex conjugation fixes `H²(π, π̄)`: the class descends.
* `bell_h2_split`, `bell_h2_inert`: the Bell series of `h2Fun · h2TwFun` (S62's `L(H²/ℚ)` and
  its `χ₋₄` twist) at a split prime is the product of the factors at `𝔭` and `𝔭̄`, and at an inert
  prime it is `1/V₂ ε λ_{−X}(H²(α², β²))`, the factor of the one prime `(p)` of `ℤ[i]`. Globally
  this is S62's `LH2Gauss_mul_eq`.

The λ-ring calculus is classical (Grothendieck 1958; Atiyah–Tall 1969); the Hodge numbers of
abelian varieties are those of an exterior algebra (Weil); the factorisation of `L(H²)` by
Künneth is S62's.
-/

open PowerSeries TauCeti TauCeti.PreLambdaStructure
open MonoidAlgebra (of single of_apply smul_single single_mul_single)
open TauTrack.CauchyDirichlet TauTrack.S73.LambdaWitt TauTrack.S62
open TauTrack.S41 TauTrack.S54 TauTrack.S56

namespace TauTrack.S73.LambdaH2

/-! ## Hodge numbers of `Eⁿ` -/

section Hodge

variable {M : Type*} [CommMonoid M]

theorem nsmul_of (n : ℕ) (m : M) : n • of ℤ M m = single m (n : ℤ) := by
  rw [of_apply, smul_single, nsmul_eq_mul, mul_one]

theorem lambda_nsmul_of (n k : ℕ) (m : M) :
    (lineMonomial M).lambda k (n • of ℤ M m) = single (m ^ k) (n.choose k : ℤ) := by
  rw [nsmul_of, lineMonomial_lambda_single, Ring.choose_natCast]

/-- **The Hodge numbers of `Eⁿ`**: `λᵏ(n([a] + [b])) = Σ_{i+j=k} C(n,i) C(n,j) [aⁱbʲ]`. -/
theorem lambda_hodge (n k : ℕ) (a b : M) :
    (lineMonomial M).lambda k (n • (of ℤ M a + of ℤ M b)) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
        single (a ^ ij.1 * b ^ ij.2) ((n.choose ij.1 * n.choose ij.2 : ℕ) : ℤ) := by
  rw [nsmul_add, (lineMonomial M).lambda_add]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [lambda_nsmul_of, lambda_nsmul_of, single_mul_single, Nat.cast_mul]

/-- `H²(E)` is the Tate class: `λ²([a] + [b]) = [ab]`. -/
theorem lambda_two_E (a b : M) :
    (lineMonomial M).lambda 2 (of ℤ M a + of ℤ M b) = of ℤ M (a * b) := by
  have h := lambda_hodge 1 2 a b
  rw [one_smul] at h
  rw [h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => single (a ^ i * b ^ j) ((Nat.choose 1 i * Nat.choose 1 j : ℕ) : ℤ))]
  simp [Finset.sum_range_succ, of_apply]

/-- **`H²(E × E) = φ² + φ̄² + 4φφ̄`**: `λ²(2([a] + [b])) = [a²] + [b²] + 4[ab]`. -/
theorem lambda_two_H1 (a b : M) :
    (lineMonomial M).lambda 2 (2 • (of ℤ M a + of ℤ M b)) =
      of ℤ M (a ^ 2) + of ℤ M (b ^ 2) + 4 • of ℤ M (a * b) := by
  rw [lambda_hodge, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => single (a ^ i * b ^ j) ((Nat.choose 2 i * Nat.choose 2 j : ℕ) : ℤ))]
  simp [Finset.sum_range_succ, of_apply]
  abel

end Hodge

/-! ## Euler factors -/

section Euler

variable {S : Type*} [CommRing S]

variable (S) in
/-- Evaluation `ℤ[S] → S`, `[s] ↦ s`. -/
noncomputable def ev : MonoidAlgebra ℤ S →+* S :=
  (MonoidAlgebra.lift ℤ S S (MonoidHom.id S)).toRingHom

@[simp] theorem ev_of (s : S) : ev S (of ℤ S s) = s := by
  simp [ev]

@[simp] theorem ev_single (s : S) (c : ℤ) : ev S (single s c) = c • s := by
  simp [ev, MonoidAlgebra.lift_single]

/-- `det(1 − Frob·X)` of a virtual sum `z` of Frobenius eigenvalues: `ε(λ_{−X}(z))`. -/
noncomputable def eulerFactor (z : MonoidAlgebra ℤ S) : S⟦X⟧ :=
  PowerSeries.map (ev S) (rescale (-1) ((lineMonomial S).totalSeries z))

theorem eulerFactor_add (z w : MonoidAlgebra ℤ S) :
    eulerFactor (z + w) = eulerFactor z * eulerFactor w := by
  rw [eulerFactor, totalSeries_add, map_mul, map_mul]
  rfl

theorem eulerFactor_nsmul (n : ℕ) (z : MonoidAlgebra ℤ S) :
    eulerFactor (n • z) = eulerFactor z ^ n := by
  rw [eulerFactor, totalSeries_nsmul, map_pow, map_pow]
  rfl

theorem eulerFactor_of (s : S) : eulerFactor (of ℤ S s) = 1 - C s * X := by
  rw [eulerFactor, totalSeries_lineMonomial_of]
  ext n
  rw [PowerSeries.coeff_map, coeff_rescale]
  rcases n with _ | _ | n <;> simp [coeff_one]

theorem constantCoeff_eulerFactor (z : MonoidAlgebra ℤ S) :
    constantCoeff (eulerFactor z) = 1 := by
  rw [eulerFactor, ← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_rescale_totalSeries, map_one]

/-- The Euler factor is the series of the Witt vector `ε(σ z)`. -/
theorem wittSeries_map_toWitt (z : MonoidAlgebra ℤ S) :
    wittSeries (BigWittVector.map (ev S) (toWitt (lineMonomial S) z)).coeff = eulerFactor z := by
  have e : (BigWittVector.map (ev S) (toWitt (lineMonomial S) z)).coeff =
      ev S ∘ (toWitt (lineMonomial S) z).coeff :=
    funext fun n => BigWittVector.coeff_map _ _ _
  rw [e, ← wittSeries_map, wittSeries_toWitt]
  rfl

/-- **The multiplicative extension principle.** Two families of series with constant term `1`
that turn sums into products agree on `ℤ[S]` once they agree on every `[s]`. -/
theorem eq_of_eq_on_of {F G : MonoidAlgebra ℤ S → S⟦X⟧}
    (hF : ∀ z w, F (z + w) = F z * F w) (hG : ∀ z w, G (z + w) = G z * G w)
    (hF1 : ∀ z, constantCoeff (F z) = 1) (hG1 : ∀ z, constantCoeff (G z) = 1)
    (h : ∀ s, F (of ℤ S s) = G (of ℤ S s)) (z : MonoidAlgebra ℤ S) : F z = G z := by
  let φ : MonoidAlgebra ℤ S →+ BigWittVector ⊤ S :=
    AddMonoidHom.mk' (fun z => ofSeries (F z)) fun z w => wittSeries_injective (by
      rw [wittSeries_add, wittSeries_ofSeries (hF1 _), wittSeries_ofSeries (hF1 _),
        wittSeries_ofSeries (hF1 _), hF])
  let γ : MonoidAlgebra ℤ S →+ BigWittVector ⊤ S :=
    AddMonoidHom.mk' (fun z => ofSeries (G z)) fun z w => wittSeries_injective (by
      rw [wittSeries_add, wittSeries_ofSeries (hG1 _), wittSeries_ofSeries (hG1 _),
        wittSeries_ofSeries (hG1 _), hG])
  have key : φ z = γ z := by
    induction z using MonoidAlgebra.induction_on with
    | of s => exact congrArg ofSeries (h s)
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | smul r x hx => rw [← Int.cast_smul_eq_zsmul ℤ r x, map_zsmul, map_zsmul, hx]
  rw [← wittSeries_ofSeries (hF1 z), ← wittSeries_ofSeries (hG1 z)]
  exact congrArg (fun x : BigWittVector ⊤ S => wittSeries x.coeff) key

theorem constantCoeff_V (d : ℕ) (F : S⟦X⟧) : constantCoeff (V d F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_V, ite_eq_left (dvd_zero d), Nat.zero_div,
    coeff_zero_eq_constantCoeff_apply]

theorem V_two_one_sub (a : S) : V 2 (1 - C a * X) = 1 - C a * X ^ 2 := by
  rw [← wittSeries_teichmuller, ← wittSeries_versch two_ne_zero,
    wittSeries_versch_teichmuller two_ne_zero]

/-- **`[a] + [−a] = V₂[a²]`**: the Frobenius eigenvalues `±a` of an induced representation at an
inert prime are the Verschiebung of the eigenvalue `a²` of `Frob²`. -/
theorem teichmuller_add_teichmuller_neg (a : S) :
    teichmuller a + teichmuller (-a) = versch 2 (teichmuller (a ^ 2)) :=
  wittSeries_injective (by
    rw [wittSeries_add, wittSeries_teichmuller, wittSeries_teichmuller,
      wittSeries_versch_teichmuller two_ne_zero, map_neg, map_pow]
    ring)

/-- **Graeffe's root-squaring, λ-ring form**:
`ε λ_{−X}(z) · ε λ_{−X}([−1]z) = V₂ ε λ_{−X}(ψ² z)`, i.e.
`det(1 − FX) det(1 + FX) = det(1 − F²X²)`. -/
theorem graeffe (z : MonoidAlgebra ℤ S) :
    eulerFactor z * eulerFactor (of ℤ S (-1) * z) =
      V 2 (eulerFactor ((lineMonomial S).adams 2 z)) := by
  refine eq_of_eq_on_of (F := fun z => eulerFactor z * eulerFactor (of ℤ S (-1) * z))
    (G := fun z => V 2 (eulerFactor ((lineMonomial S).adams 2 z))) ?_ ?_ ?_ ?_ ?_ z
  · intro z w
    simp only [mul_add, eulerFactor_add]
    ring
  · intro z w
    simp only [map_add, eulerFactor_add, V_mul two_ne_zero]
  · intro z
    simp only [map_mul, constantCoeff_eulerFactor, mul_one]
  · intro z
    simp only [constantCoeff_V, constantCoeff_eulerFactor]
  · intro s
    rw [← map_mul (of ℤ S), (isLine_lineMonomial_of s).adams_eq_pow two_ne_zero, ← map_pow,
      eulerFactor_of, eulerFactor_of, eulerFactor_of, V_two_one_sub]
    simp only [map_mul, map_neg, map_one, map_pow]
    ring

/-- **Twisting by a character with value `−1` is `X ↦ −X`.** -/
theorem eulerFactor_twist (z : MonoidAlgebra ℤ S) :
    eulerFactor (of ℤ S (-1) * z) = rescale (-1) (eulerFactor z) := by
  refine eq_of_eq_on_of (F := fun z => eulerFactor (of ℤ S (-1) * z))
    (G := fun z => rescale (-1) (eulerFactor z)) ?_ ?_ ?_ ?_ ?_ z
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
    rcases n with _ | _ | n <;> simp [coeff_one]

end Euler

/-! ## `H²(E × E)` -/

section H2

variable {S : Type*} [CommRing S]

/-- `H²(E × E) = λ²(H¹(E) ⊕ H¹(E))`, for Frobenius eigenvalues `a, b` on `H¹(E)`. -/
noncomputable def H2 (a b : S) : MonoidAlgebra ℤ S :=
  (lineMonomial S).lambda 2 (2 • (of ℤ S a + of ℤ S b))

theorem H2_eq (a b : S) : H2 a b = of ℤ S (a ^ 2) + of ℤ S (b ^ 2) + 4 • of ℤ S (a * b) :=
  lambda_two_H1 a b

/-- **The swap**: `H²` is symmetric in the two eigenvalues. -/
theorem H2_comm (a b : S) : H2 a b = H2 b a := by
  rw [H2, H2, add_comm]

/-- **A map of eigenvalues is a λ-ring map**: a monoid map `σ` gives TauCeti's morphism
`lineMonomialMapDomain σ`, and `σ H²(a, b) = H²(σa, σb)`. -/
theorem lineMonomialMapDomain_H2 {T : Type*} [CommRing T] (σ : S →* T) (a b : S) :
    lineMonomialMapDomain σ (H2 a b) = H2 (σ a) (σ b) := by
  have hof : ∀ m, lineMonomialMapDomain σ (of ℤ S m) = of ℤ T (σ m) := fun m => by
    simp [of_apply]
  rw [H2_eq, H2_eq, map_add, map_add, map_nsmul, hof, hof, hof, map_pow σ, map_pow σ, map_mul σ]

/-- **Galois descent of `H²`**: complex conjugation, acting on eigenvalues as a λ-ring map, fixes
`H²(π, π̄)`, because it swaps the two eigenvalues. -/
theorem conj_H2 (π : ℂ) :
    lineMonomialMapDomain (starRingEnd ℂ : ℂ →* ℂ) (H2 π (starRingEnd ℂ π)) =
      H2 π (starRingEnd ℂ π) := by
  rw [lineMonomialMapDomain_H2]
  simp only [MonoidHom.coe_ofClass, Complex.conj_conj]
  exact H2_comm _ _

/-- **The six eigenvalues on `H²`**: `α², β²` and `αβ` four times. -/
theorem eulerFactor_H2 (α β : S) :
    eulerFactor (H2 α β) =
      (1 - C (α * β) * X) ^ 4 * ((1 - C (α ^ 2) * X) * (1 - C (β ^ 2) * X)) := by
  rw [H2_eq, eulerFactor_add, eulerFactor_add, eulerFactor_nsmul, eulerFactor_of, eulerFactor_of,
    eulerFactor_of]
  ring

/-- **S62's Künneth polynomial from the λ-ring**: `ε(λ_{−X}(H²)) = h2CharPoly(α + β, αβ)`. -/
theorem eulerFactor_H2_eq_h2CharPoly (α β : S) :
    eulerFactor (H2 α β) = ((h2CharPoly (α + β) (α * β) : Polynomial S) : S⟦X⟧) := by
  rw [h2CharPoly_eq_prod, eulerFactor_H2]
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_C, Polynomial.coe_X]

theorem adams_H2 (a b : S) {n : ℕ} (hn : n ≠ 0) :
    (lineMonomial S).adams n (H2 a b) =
      of ℤ S (a ^ 2) ^ n + of ℤ S (b ^ 2) ^ n + 4 • of ℤ S (a * b) ^ n := by
  rw [H2_eq, map_add, map_add, map_nsmul, (isLine_lineMonomial_of _).adams_eq_pow hn,
    (isLine_lineMonomial_of _).adams_eq_pow hn, (isLine_lineMonomial_of _).adams_eq_pow hn]

/-- `ψ²` squares the eigenvalues: `ψ² H²(a, b) = H²(a², b²)`. -/
theorem adams_two_H2 (a b : S) : (lineMonomial S).adams 2 (H2 a b) = H2 (a ^ 2) (b ^ 2) := by
  rw [adams_H2 a b two_ne_zero, H2_eq, ← map_pow, ← map_pow, ← map_pow, mul_pow]

/-- **The trace of `Frobⁿ` on `H²`**: `ε(ψⁿ H²) = α²ⁿ + β²ⁿ + 4(αβ)ⁿ`. -/
theorem ev_adams_H2 (α β : S) {n : ℕ} (hn : n ≠ 0) :
    ev S ((lineMonomial S).adams n (H2 α β)) = α ^ (2 * n) + β ^ (2 * n) + 4 * (α * β) ^ n := by
  have h4 : ev S (4 : MonoidAlgebra ℤ S) = 4 := map_ofNat _ 4
  rw [adams_H2 α β hn]
  simp only [map_add, map_pow, map_mul, ev_of, nsmul_eq_mul, Nat.cast_ofNat, h4]
  ring

end H2

/-! ## The Bell series of `L(H²/ℚ)` and of its twist -/

section Bell

/-- Witness: every monic quadratic over `ℂ` splits. -/
theorem exists_add_mul_eq (t q : ℂ) : ∃ α β : ℂ, α + β = t ∧ α * β = q := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - 4 * q) two_pos
  exact ⟨(t + d) / 2, (t - d) / 2, by ring, by linear_combination (-1 / 4 : ℂ) * hd⟩

theorem map_h2CharPoly (a d : ℤ) :
    PowerSeries.map (Int.castRingHom ℂ) ((h2CharPoly a d : Polynomial ℤ) : PowerSeries ℤ) =
      ((h2CharPoly (a : ℂ) (d : ℂ) : Polynomial ℂ) : PowerSeries ℂ) := by
  simp only [h2CharPoly, tensorCharPoly, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X,
    map_mul, map_pow, map_sub, map_add, map_one, PowerSeries.map_C, PowerSeries.map_X,
    Int.coe_castRingHom]
  push_cast
  rfl

theorem bell_pmul_chiA (p : ℕ) (f : ArithmeticFunction ℤ) :
    TauTrack.bell p (chiA.pmul f) = rescale (ZMod.χ₄ (p : ZMod 4)) (TauTrack.bell p f) := by
  ext k
  rw [coeff_bell, coeff_rescale, coeff_bell, ArithmeticFunction.pmul_apply, chiA_apply,
    Nat.cast_pow, map_pow]

theorem map_rescale (a : ℤ) (F : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom ℂ) (rescale a F) =
      rescale (a : ℂ) (PowerSeries.map (Int.castRingHom ℂ) F) := by
  ext n
  simp [coeff_rescale, PowerSeries.coeff_map]

/-- **`L(H²/ℚ)` at an odd prime from the λ-ring**: with `α + β = a_p(E)` and `αβ = p`, the Bell
series of `h2Fun` is `1/ε(λ_{−X}(λ²(2([α] + [β]))))`. -/
theorem bell_h2Fun_mul_eulerFactor (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {α β : ℂ}
    (hsum : α + β = ((curve32 (ZMod p)).frobeniusTrace : ℂ)) (hprod : α * β = p) :
    PowerSeries.map (Int.castRingHom ℂ) (TauTrack.bell p h2Fun) * eulerFactor (H2 α β) = 1 := by
  rw [eulerFactor_H2_eq_h2CharPoly, hsum, hprod,
    show (p : ℂ) = ((p : ℤ) : ℂ) from (Int.cast_natCast p).symm, ← map_h2CharPoly, ← map_mul,
    bell_h2Fun_mul_h2CharPoly p hp2, map_one]

/-- **A split prime**: `χ₋₄(p) = 1`, and the Bell series of `L(H²/ℚ) · L(H²/ℚ ⊗ χ₋₄)` is the
product of the factors at `𝔭` and at `𝔭̄`, which carry the swapped parameters `(α, β)`, `(β, α)`. -/
theorem bell_h2_split (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) {α β : ℂ}
    (hsum : α + β = ((curve32 (ZMod p)).frobeniusTrace : ℂ)) (hprod : α * β = p) :
    PowerSeries.map (Int.castRingHom ℂ) (TauTrack.bell p h2Fun) *
      PowerSeries.map (Int.castRingHom ℂ) (TauTrack.bell p h2TwFun) *
      (eulerFactor (H2 α β) * eulerFactor (H2 β α)) = 1 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp4
  have h := bell_h2Fun_mul_eulerFactor p hp2 hsum hprod
  rw [h2TwFun, bell_pmul_chiA, ZMod.χ₄_nat_one_mod_four hp4, rescale_one, RingHom.id_apply,
    H2_comm β α]
  calc _ = (PowerSeries.map (Int.castRingHom ℂ) (TauTrack.bell p h2Fun) *
        eulerFactor (H2 α β)) ^ 2 := by ring
    _ = 1 := by rw [h, one_pow]

/-- **An inert prime**: `χ₋₄(p) = −1`, and the Bell series of `L(H²/ℚ) · L(H²/ℚ ⊗ χ₋₄)` is
`1/V₂ ε λ_{−X}(H²(α², β²))`, the factor of the one prime `(p)` of `ℤ[i]`, of norm `p²`, whose
Frobenius is `Frob_p²`. -/
theorem bell_h2_inert (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) {α β : ℂ}
    (hsum : α + β = ((curve32 (ZMod p)).frobeniusTrace : ℂ)) (hprod : α * β = p) :
    PowerSeries.map (Int.castRingHom ℂ) (TauTrack.bell p h2Fun) *
      PowerSeries.map (Int.castRingHom ℂ) (TauTrack.bell p h2TwFun) *
      V 2 (eulerFactor (H2 (α ^ 2) (β ^ 2))) = 1 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp4
  have h := bell_h2Fun_mul_eulerFactor p hp2 hsum hprod
  have ht := congrArg (rescale (-1 : ℂ)) h
  rw [map_mul, map_one, ← eulerFactor_twist] at ht
  rw [h2TwFun, bell_pmul_chiA, ZMod.χ₄_nat_three_mod_four hp4, map_rescale, ← adams_two_H2,
    ← graeffe]
  push_cast
  calc _ = (PowerSeries.map (Int.castRingHom ℂ) (TauTrack.bell p h2Fun) *
        eulerFactor (H2 α β)) * (rescale (-1 : ℂ)
          (PowerSeries.map (Int.castRingHom ℂ) (TauTrack.bell p h2Fun)) *
          eulerFactor (of ℤ ℂ (-1) * H2 α β)) := by ring
    _ = 1 := by rw [h, ht, one_mul]

end Bell

end TauTrack.S73.LambdaH2
