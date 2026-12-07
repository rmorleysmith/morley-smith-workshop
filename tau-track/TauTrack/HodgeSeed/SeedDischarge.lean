import TauTrack.S52.SeedFamily
import TauTrack.S47.Divisors
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# The seed of the Weil family at `k = 2`: the Weil classes are products of divisor classes

S52's `weil_algebraic_on_weilFamily` (`S52/SeedFamily.lean`) makes the two Weil classes algebraic
on every member of the family of Weil type, from S48's `SemiregularTransport` and a seed
hypothesis

  `hseed : weilRe k k ∈ Alg (seedP Z₀) ∧ weilIm k k ∈ Alg (seedP Z₀)`.

`Alg` is a parameter, so `hseed` is not true for every `Alg` (for `Alg = ∅` the transport holds
and `hseed` fails: S48's `semiregularTransport_empty`). What is true is that at the seed the Weil
classes are products of divisor classes; then `hseed` holds for every `Alg` that contains those
products. This file proves it at `k = 2` (abelian fourfolds), in the coordinates of S48's
`MarkmanShape.lean`, and removes `hseed` from S52's theorem.

**Divisor classes.**
* `IsKPoint d x`: `x` lies in `K^{k ⊕ k}`, `K = ℚ(√−d)` embedded by `√−d ↦ i√d` (the rational
  structure behind `IsKRational`).
* `IsDivisorForm d P E`: `E` is a real alternating form on `ℂ^{k ⊕ k}`, of Riemann type for the
  member `P` (`E(Jx, Jy) = E(x, y)`, S47's `IsRiemannType`), and rational on `K`-points. By the
  theorem of Appell and Humbert these are the classes of `NS(A) ⊗ ℚ` (`[memory]`:
  Birkenhake–Lange, *Complex Abelian Varieties*, §2.2).
* `formRe`, `formIm`, `formMix`: `Ω(Re x, Re y)`, `Ω(Im x, Im y)`, `Ω(Re x, Im y) + Ω(Im x, Re y)`,
  `Ω` the standard symplectic form. `isDivisorForm_formRe`, `isDivisorForm_formIm`,
  `isDivisorForm_formMix`: **at every seed `seedP Z`, every `k` and `d > 0`, the forms `formRe`,
  `d⁻¹·formIm` and `(√d)⁻¹·formMix` are divisor classes.** In `K`-coordinates the seed is `X × X`
  (`X = ℂ^k/(ℤ^k + Zℤ^k)`; real parts, and imaginary parts over `√d`), and the three are
  `p₁*Θ`, `p₂*Θ` and `m*Θ − p₁*Θ − p₂*Θ` (`[hand]`): S48's `A`, `B`, `π` up to the factors.

**Products.**
* `formWedge E F`: the product of two classes of degree 2 (the six shuffles of four vectors).
  `divisorProducts d P`: the real span of the products of two divisor classes at `P`.
  `formWedge_mem_divisorProducts`: products of real combinations of divisor classes lie in it.
  `divisorProducts_le_hodge`: **they are Hodge classes** at every invertible member.
* `weilForm_two`: **`det_K = −½·Ω_ℂ ∧ Ω_ℂ` on `ℂ^{2 ⊕ 2}`** (the Pfaffian identity; in the order
  `inl 0, inl 1, inr 0, inr 1` the Pfaffian of `Ω` is `−1`), through TauCeti's `det_fin_four`.
  `omegaC_eq`: `Ω_ℂ = R + i·M` with `R = formRe − formIm` and `M = formMix`.
* `weilRe_two_eq`, `weilIm_two_eq`: **`Re det = −½(R ∧ R − M ∧ M)` and
  `Im det = −½(R ∧ M + M ∧ R)`**, the two parts of `−½(R + iM)²`: stage 6(a)'s
  `(B − dA + √−d·π)²/2` of S48, now in the coordinates where the transport is stated.
* `weil_mem_divisorProducts`: **at every seed `seedP Z` and every `d > 0`, both Weil classes are
  real combinations of products of two divisor classes.** (The coefficient of `weilIm` involves
  `√d`: `weilIm` is `√d` times a rational class.)

**The seed discharged.**
* `hseed_two`: `hseed` at `k = 2`, for every `Alg` with `divisorProducts d (seedP Z₀) ⊆ Alg`.
* `weil_algebraic_on_weilFamily_two`, `weil_algebraic_on_seedFamily_two`: S52's two transport
  theorems at `k = 2`, with `hseed` replaced by
  `hAlg : divisorProducts d (seedP Z₀) ⊆ Alg (seedP Z₀)`.
  `hAlg` does not mention the Weil classes. It holds for the real span of the classes of algebraic
  cycles: the class of an intersection of divisors is the product of their classes (`[memory]`:
  Fulton, *Intersection Theory*, Ch. 19), and a rational form of Riemann type is the class of a
  divisor (Appell–Humbert, `[memory]`). The remaining hypothesis is `SemiregularTransport`.
* `weilFamily_two_hypotheses_hold`: **witness**: with the Hodge classes for `Alg`, `hAlg` and both
  transports hold together, so the hypotheses are consistent.

**Why `Alg` is not taken to be `divisorProducts` itself.** For that `Alg` the transport is false.
A general member of the Weil family has `End⁰ = K` and Néron–Severi rank one, and its Weil classes
are not in the span of the square of the polarisation (Weil, "Abelian varieties and the Hodge
ring", 1977; van Geemen's notes on the Hodge conjecture for abelian varieties, 1994; both
`[memory]`). Products of divisors stop at the seed (`docs/HODGE-STATUS.md` §7); the transport is
what carries the Weil classes beyond them (Markman's theorem at `k = 2`).

Not used: S52's `spInvariants_four_eq_span` (the same statement in the rational bitmask model of
`⋀⁴ ℚ⁸`, through `MaskBridge.lean`). The identity is proved here directly in MarkmanShape's
coordinates, so S48's `WeilHodge.lean` is not imported and no `weilRe` is renamed.

(S77, 7 Dec 2026.)
-/

namespace TauTrack.HodgeSeed

open Matrix Complex TauTrack.S47 TauTrack.S48 TauTrack.S51 TauTrack.S52 TauTrack.Siegel

section Forms

variable {k : ℕ}

/-- The real parts of the coordinates, `ℂ^{k ⊕ k} → ℝ^{k ⊕ k}`, as an `ℝ`-linear map. -/
noncomputable def reCoord (k : ℕ) : (Fin k ⊕ Fin k → ℂ) →ₗ[ℝ] (Fin k ⊕ Fin k → ℝ) where
  toFun x j := (x j).re
  map_add' x y := by ext j; simp
  map_smul' c x := by ext j; simp

/-- The imaginary parts of the coordinates, as an `ℝ`-linear map. -/
noncomputable def imCoord (k : ℕ) : (Fin k ⊕ Fin k → ℂ) →ₗ[ℝ] (Fin k ⊕ Fin k → ℝ) where
  toFun x j := (x j).im
  map_add' x y := by ext j; simp
  map_smul' c x := by ext j; simp

@[simp] theorem reCoord_apply (x : Fin k ⊕ Fin k → ℂ) (j : Fin k ⊕ Fin k) :
    reCoord k x j = (x j).re := rfl

@[simp] theorem imCoord_apply (x : Fin k ⊕ Fin k → ℂ) (j : Fin k ⊕ Fin k) :
    imCoord k x j = (x j).im := rfl

/-- The standard symplectic form `Ω(u, w) = u ⬝ J w` on `ℝ^{k ⊕ k}`. -/
noncomputable def omegaR (k : ℕ) : LinearMap.BilinForm ℝ (Fin k ⊕ Fin k → ℝ) :=
  Matrix.toBilin' (Matrix.J (Fin k) ℝ)

theorem omegaR_apply (u w : Fin k ⊕ Fin k → ℝ) :
    omegaR k u w = u ⬝ᵥ (Matrix.J (Fin k) ℝ *ᵥ w) :=
  Matrix.toBilin'_apply' _ _ _

/-- `Ω` is alternating: `Ω(u, w) = −Ω(w, u)`. -/
theorem omegaR_swap (u w : Fin k ⊕ Fin k → ℝ) : omegaR k u w = -omegaR k w u := by
  rw [omegaR_apply, omegaR_apply, dotProduct_mulVec, ← mulVec_transpose, J_transpose,
    neg_mulVec, neg_dotProduct, dotProduct_comm]

theorem omegaR_self (u : Fin k ⊕ Fin k → ℝ) : omegaR k u u = 0 := by
  have h := omegaR_swap u u
  linarith

/-- A matrix with `AᵀJA = J` preserves `Ω`. -/
theorem omegaR_mulVec {A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ}
    (hA : Aᵀ * Matrix.J (Fin k) ℝ * A = Matrix.J (Fin k) ℝ) (u w : Fin k ⊕ Fin k → ℝ) :
    omegaR k (A *ᵥ u) (A *ᵥ w) = omegaR k u w := by
  rw [omegaR_apply, omegaR_apply, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec, hA]

/-- `Ω(Re x, Re y)`. -/
noncomputable def formRe (k : ℕ) : LinearMap.BilinForm ℝ (Fin k ⊕ Fin k → ℂ) :=
  (omegaR k).comp (reCoord k) (reCoord k)

/-- `Ω(Im x, Im y)`. -/
noncomputable def formIm (k : ℕ) : LinearMap.BilinForm ℝ (Fin k ⊕ Fin k → ℂ) :=
  (omegaR k).comp (imCoord k) (imCoord k)

/-- `Ω(Re x, Im y) + Ω(Im x, Re y)`. -/
noncomputable def formMix (k : ℕ) : LinearMap.BilinForm ℝ (Fin k ⊕ Fin k → ℂ) :=
  (omegaR k).comp (reCoord k) (imCoord k) + (omegaR k).comp (imCoord k) (reCoord k)

theorem formRe_apply (x y : Fin k ⊕ Fin k → ℂ) :
    formRe k x y = omegaR k (reCoord k x) (reCoord k y) := rfl

theorem formIm_apply (x y : Fin k ⊕ Fin k → ℂ) :
    formIm k x y = omegaR k (imCoord k x) (imCoord k y) := rfl

theorem formMix_apply (x y : Fin k ⊕ Fin k → ℂ) :
    formMix k x y = omegaR k (reCoord k x) (imCoord k y) +
      omegaR k (imCoord k x) (reCoord k y) := rfl

/-- A real matrix acting on `ℂ^{k ⊕ k}` acts on the real parts. -/
theorem reCoord_cx_mulVec (A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ)
    (x : Fin k ⊕ Fin k → ℂ) : reCoord k (cx A *ᵥ x) = A *ᵥ reCoord k x := by
  ext j
  simp [mulVec, dotProduct, cx, Complex.re_sum]

/-- A real matrix acting on `ℂ^{k ⊕ k}` acts on the imaginary parts. -/
theorem imCoord_cx_mulVec (A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ)
    (x : Fin k ⊕ Fin k → ℂ) : imCoord k (cx A *ᵥ x) = A *ᵥ imCoord k x := by
  ext j
  simp [mulVec, dotProduct, cx, Complex.im_sum]

end Forms

section Divisors

variable {k : ℕ}

/-- **A point of `K^{k ⊕ k}`**, `K = ℚ(√−d)` embedded in `ℂ` by `√−d ↦ i√d`. -/
def IsKPoint (d : ℝ) (x : Fin k ⊕ Fin k → ℂ) : Prop :=
  ∀ j, ∃ a b : ℚ, x j = (a : ℂ) + (b : ℂ) * (I * (Real.sqrt d : ℂ))

/-- **A divisor class at the member `P`**: a real bilinear form on `ℂ^{k ⊕ k}` that is
alternating, of Riemann type for the complex structure `Jfam k k P`, and rational on `K`-points.
(Over `ℚ` these are the first Chern classes of line bundles, by Appell–Humbert, `[memory]`.) -/
def IsDivisorForm (d : ℝ) (P : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ)
    (E : LinearMap.BilinForm ℝ (Fin k ⊕ Fin k → ℂ)) : Prop :=
  (∀ x, E x x = 0) ∧ IsRiemannType (Jreal P) E ∧
    ∀ x y, IsKPoint d x → IsKPoint d y → ∃ q : ℚ, E x y = q

/-- The divisor classes at the member `P`. -/
def divisorForms (d : ℝ) (P : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ) :
    Set (LinearMap.BilinForm ℝ (Fin k ⊕ Fin k → ℂ)) :=
  {E | IsDivisorForm d P E}

/-- The entries of `J` are rational. -/
theorem J_ratCast (i j : Fin k ⊕ Fin k) :
    Matrix.J (Fin k) ℝ i j = ((Matrix.J (Fin k) ℚ i j : ℚ) : ℝ) := by
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply] <;>
    split_ifs <;> simp

/-- `Ω` takes rational values on rational vectors. -/
theorem omegaR_ratCast (a b : Fin k ⊕ Fin k → ℚ) :
    omegaR k (fun j => (a j : ℝ)) (fun j => (b j : ℝ)) =
      ((a ⬝ᵥ (Matrix.J (Fin k) ℚ *ᵥ b) : ℚ) : ℝ) := by
  simp only [omegaR_apply, dotProduct, mulVec, J_ratCast]
  push_cast
  rfl

/-- A `K`-point has rational real part and imaginary part in `√d·ℚ^{k ⊕ k}`. -/
theorem exists_coords_of_isKPoint {d : ℝ} {x : Fin k ⊕ Fin k → ℂ} (hx : IsKPoint d x) :
    ∃ a b : Fin k ⊕ Fin k → ℚ, reCoord k x = (fun j => (a j : ℝ)) ∧
      imCoord k x = Real.sqrt d • (fun j => (b j : ℝ)) := by
  choose a b hab using hx
  refine ⟨a, b, ?_, ?_⟩
  · ext j
    simp [hab j]
  · ext j
    simp [hab j]
    ring

/-- The complex structure of `ℂ^k/(ℤ^k + Zℤ^k)` preserves `Ω`. -/
theorem siegelJ_transpose_J (Z : SiegelUpperHalfSpace (Fin k)) :
    (siegelJ Z)ᵀ * Matrix.J (Fin k) ℝ * siegelJ Z = Matrix.J (Fin k) ℝ := by
  have hYs : (Z.1.map Complex.im).IsSymm := by
    have h := Z.2.2.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  exact transpose_mul_J_mul_complexStructure (isSymm_map_re Z.2.1) hYs Z.2.2.det_pos.ne'.isUnit

/-- At the seed the complex structure is the real matrix `J_Z`, acting on `ℂ^{k ⊕ k}`. -/
theorem jreal_seedP (Z : SiegelUpperHalfSpace (Fin k)) (x : Fin k ⊕ Fin k → ℂ) :
    Jreal (seedP Z) x = cx (siegelJ Z) *ᵥ x := by
  simp only [Jreal, LinearMap.restrictScalars_apply, Matrix.toLin'_apply, jfam_seedP]
  rfl

/-- **`Ω(Re, Re)` is a divisor class at every seed** (the polarisation of the first factor). -/
theorem isDivisorForm_formRe (d : ℝ) (Z : SiegelUpperHalfSpace (Fin k)) :
    IsDivisorForm d (seedP Z) (formRe k) := by
  refine ⟨fun x => omegaR_self _, fun x y => ?_, fun x y hx hy => ?_⟩
  · rw [jreal_seedP, jreal_seedP, formRe_apply, formRe_apply, reCoord_cx_mulVec,
      reCoord_cx_mulVec, omegaR_mulVec (siegelJ_transpose_J Z)]
  · obtain ⟨a, b, ha, -⟩ := exists_coords_of_isKPoint hx
    obtain ⟨a', b', ha', -⟩ := exists_coords_of_isKPoint hy
    exact ⟨_, by rw [formRe_apply, ha, ha', omegaR_ratCast]⟩

/-- **`d⁻¹·Ω(Im, Im)` is a divisor class at every seed** (the polarisation of the second
factor). -/
theorem isDivisorForm_formIm {d : ℝ} (hd : 0 < d) (Z : SiegelUpperHalfSpace (Fin k)) :
    IsDivisorForm d (seedP Z) (d⁻¹ • formIm k) := by
  refine ⟨fun x => ?_, fun x y => ?_, fun x y hx hy => ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, formIm_apply, omegaR_self, smul_zero]
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      jreal_seedP, jreal_seedP, formIm_apply, formIm_apply, imCoord_cx_mulVec,
      imCoord_cx_mulVec, omegaR_mulVec (siegelJ_transpose_J Z)]
  · obtain ⟨a, b, -, hb⟩ := exists_coords_of_isKPoint hx
    obtain ⟨a', b', -, hb'⟩ := exists_coords_of_isKPoint hy
    refine ⟨b ⬝ᵥ (Matrix.J (Fin k) ℚ *ᵥ b'), ?_⟩
    rw [LinearMap.smul_apply, LinearMap.smul_apply, formIm_apply, hb, hb', LinearMap.map_smul₂,
      map_smul, omegaR_ratCast, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc (Real.sqrt d),
      Real.mul_self_sqrt hd.le, inv_mul_cancel_left₀ hd.ne']

/-- **`(√d)⁻¹·(Ω(Re, Im) + Ω(Im, Re))` is a divisor class at every seed** (the mixed class
`m*Θ − p₁*Θ − p₂*Θ`). -/
theorem isDivisorForm_formMix {d : ℝ} (hd : 0 < d) (Z : SiegelUpperHalfSpace (Fin k)) :
    IsDivisorForm d (seedP Z) ((Real.sqrt d)⁻¹ • formMix k) := by
  have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  refine ⟨fun x => ?_, fun x y => ?_, fun x y hx hy => ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, formMix_apply,
      omegaR_swap (reCoord k x), neg_add_cancel, smul_zero]
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      jreal_seedP, jreal_seedP, formMix_apply, formMix_apply, imCoord_cx_mulVec,
      imCoord_cx_mulVec, reCoord_cx_mulVec, reCoord_cx_mulVec,
      omegaR_mulVec (siegelJ_transpose_J Z), omegaR_mulVec (siegelJ_transpose_J Z)]
  · obtain ⟨a, b, ha, hb⟩ := exists_coords_of_isKPoint hx
    obtain ⟨a', b', ha', hb'⟩ := exists_coords_of_isKPoint hy
    refine ⟨a ⬝ᵥ (Matrix.J (Fin k) ℚ *ᵥ b') + b ⬝ᵥ (Matrix.J (Fin k) ℚ *ᵥ a'), ?_⟩
    rw [LinearMap.smul_apply, LinearMap.smul_apply, formMix_apply, ha, hb, ha', hb',
      LinearMap.map_smul₂, map_smul, omegaR_ratCast, omegaR_ratCast, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, ← mul_add, inv_mul_cancel_left₀ hs]
    push_cast
    rfl

end Divisors

section Products

/-- **The product of two classes of degree 2**, a class of degree 4 on `ℂ^{2 ⊕ 2}`: the sum over
the six ways of splitting four vectors `v₁, v₂, v₃, v₄` (indexed `inl 0, inl 1, inr 0, inr 1`)
into two ordered pairs, with the sign of the shuffle. -/
noncomputable def formWedge (E F : LinearMap.BilinForm ℝ (Fin 2 ⊕ Fin 2 → ℂ)) : WClass 2 2 :=
  fun v =>
    E (v (.inl 0)) (v (.inl 1)) * F (v (.inr 0)) (v (.inr 1))
    - E (v (.inl 0)) (v (.inr 0)) * F (v (.inl 1)) (v (.inr 1))
    + E (v (.inl 0)) (v (.inr 1)) * F (v (.inl 1)) (v (.inr 0))
    + E (v (.inl 1)) (v (.inr 0)) * F (v (.inl 0)) (v (.inr 1))
    - E (v (.inl 1)) (v (.inr 1)) * F (v (.inl 0)) (v (.inr 0))
    + E (v (.inr 0)) (v (.inr 1)) * F (v (.inl 0)) (v (.inl 1))

/-- The product of two classes of degree 2, as a bilinear map. -/
noncomputable def formWedgeL : LinearMap.BilinForm ℝ (Fin 2 ⊕ Fin 2 → ℂ) →ₗ[ℝ]
    LinearMap.BilinForm ℝ (Fin 2 ⊕ Fin 2 → ℂ) →ₗ[ℝ] WClass 2 2 :=
  LinearMap.mk₂ ℝ formWedge
    (fun E E' F => by funext v; simp only [formWedge, LinearMap.add_apply, Pi.add_apply]; ring)
    (fun c E F => by
      funext v; simp only [formWedge, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]; ring)
    (fun E F F' => by funext v; simp only [formWedge, LinearMap.add_apply, Pi.add_apply]; ring)
    (fun c E F => by
      funext v; simp only [formWedge, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]; ring)

/-- **The products of divisor classes at the member `P`**: the real span of the products `E ∧ F`
of two divisor classes. -/
noncomputable def divisorProducts (d : ℝ) (P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
    Submodule ℝ (WClass 2 2) :=
  Submodule.span ℝ (Set.image2 formWedge (divisorForms d P) (divisorForms d P))

/-- The product of two real combinations of divisor classes is a combination of products. -/
theorem formWedge_mem_divisorProducts {d : ℝ} {P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ}
    {E F : LinearMap.BilinForm ℝ (Fin 2 ⊕ Fin 2 → ℂ)}
    (hE : E ∈ Submodule.span ℝ (divisorForms d P)) (hF : F ∈ Submodule.span ℝ (divisorForms d P)) :
    formWedge E F ∈ divisorProducts d P := by
  have h := Submodule.apply_mem_map₂ formWedgeL hE hF
  rw [Submodule.map₂_span_span] at h
  exact h

/-! ### The Weil classes as products -/

/-- `Ω` on `ℂ^{2 ⊕ 2}`, extended complex-bilinearly. -/
def omegaC (x y : Fin 2 ⊕ Fin 2 → ℂ) : ℂ :=
  -(x (.inl 0) * y (.inr 0)) - x (.inl 1) * y (.inr 1) + x (.inr 0) * y (.inl 0) +
    x (.inr 1) * y (.inl 1)

/-- The same six-term product for complex-valued forms. -/
def wedgeC (f g : (Fin 2 ⊕ Fin 2 → ℂ) → (Fin 2 ⊕ Fin 2 → ℂ) → ℂ)
    (v : Fin 2 ⊕ Fin 2 → (Fin 2 ⊕ Fin 2 → ℂ)) : ℂ :=
  f (v (.inl 0)) (v (.inl 1)) * g (v (.inr 0)) (v (.inr 1))
    - f (v (.inl 0)) (v (.inr 0)) * g (v (.inl 1)) (v (.inr 1))
    + f (v (.inl 0)) (v (.inr 1)) * g (v (.inl 1)) (v (.inr 0))
    + f (v (.inl 1)) (v (.inr 0)) * g (v (.inl 0)) (v (.inr 1))
    - f (v (.inl 1)) (v (.inr 1)) * g (v (.inl 0)) (v (.inr 0))
    + f (v (.inr 0)) (v (.inr 1)) * g (v (.inl 0)) (v (.inl 1))

/-- `Ω` on `ℝ^{2 ⊕ 2}` in coordinates. -/
theorem omegaR_two (u w : Fin 2 ⊕ Fin 2 → ℝ) :
    omegaR 2 u w = -(u (.inl 0) * w (.inr 0)) - u (.inl 1) * w (.inr 1) +
      u (.inr 0) * w (.inl 0) + u (.inr 1) * w (.inl 1) := by
  simp [omegaR_apply, dotProduct, mulVec, Matrix.J, Fintype.sum_sum_type, Fin.sum_univ_two,
    Matrix.one_apply]
  ring

/-- **`Ω_ℂ = (Ω(Re, Re) − Ω(Im, Im)) + i·(Ω(Re, Im) + Ω(Im, Re))`.** -/
theorem omegaC_eq (x y : Fin 2 ⊕ Fin 2 → ℂ) :
    omegaC x y = (((formRe 2 - formIm 2) x y : ℝ) : ℂ) + I * ((formMix 2 x y : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [omegaC, formRe_apply, formIm_apply, formMix_apply, omegaR_two] <;> ring

/-- The order `inl 0, inl 1, inr 0, inr 1` of the index set. -/
def finFourEquiv : Fin 4 ≃ Fin 2 ⊕ Fin 2 where
  toFun := ![.inl 0, .inl 1, .inr 0, .inr 1]
  invFun := Sum.elim ![0, 1] ![2, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by rintro (i | i) <;> fin_cases i <;> rfl

/-- **The `K`-determinant is minus half the square of `Ω_ℂ`**: `det = −½·Ω_ℂ ∧ Ω_ℂ` on
`ℂ^{2 ⊕ 2}` (the Pfaffian of the standard form in this order is `−1`). -/
theorem weilForm_two (v : Fin 2 ⊕ Fin 2 → (Fin 2 ⊕ Fin 2 → ℂ)) :
    weilForm 2 2 v = -(1 / 2) * wedgeC omegaC omegaC v := by
  rw [Module.Basis.det_apply, ← det_submatrix_equiv_self finFourEquiv, det_fin_four]
  simp [Module.Basis.toMatrix_apply, finFourEquiv, omegaC, wedgeC]
  ring

/-- **The first Weil class is a product of degree-2 classes**:
`Re det = −½·(R ∧ R − M ∧ M)`, with `R = Ω(Re, Re) − Ω(Im, Im)` and `M = Ω(Re, Im) + Ω(Im, Re)`. -/
theorem weilRe_two_eq : weilRe 2 2 = (-(1 / 2) : ℝ) •
    (formWedge (formRe 2 - formIm 2) (formRe 2 - formIm 2) -
      formWedge (formMix 2) (formMix 2)) := by
  funext v
  simp only [weilRe, weilForm_two, wedgeC, omegaC_eq, Pi.smul_apply, Pi.sub_apply, formWedge,
    smul_eq_mul]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- **The second Weil class is a product of degree-2 classes**: `Im det = −½·(R ∧ M + M ∧ R)`. -/
theorem weilIm_two_eq : weilIm 2 2 = (-(1 / 2) : ℝ) •
    (formWedge (formRe 2 - formIm 2) (formMix 2) +
      formWedge (formMix 2) (formRe 2 - formIm 2)) := by
  funext v
  simp only [weilIm, weilForm_two, wedgeC, omegaC_eq, Pi.smul_apply, Pi.add_apply, formWedge,
    smul_eq_mul]
  simp [Complex.mul_re, Complex.mul_im]
  ring

end Products

section Seed

/-- **At the seed the Weil classes are products of divisor classes** (`k = 2`, `d > 0`). -/
theorem weil_mem_divisorProducts {d : ℝ} (hd : 0 < d) (Z : SiegelUpperHalfSpace (Fin 2)) :
    weilRe 2 2 ∈ divisorProducts d (seedP Z) ∧ weilIm 2 2 ∈ divisorProducts d (seedP Z) := by
  have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  have hRe : formRe 2 ∈ Submodule.span ℝ (divisorForms d (seedP Z)) :=
    Submodule.subset_span (isDivisorForm_formRe d Z)
  have hIm : formIm 2 ∈ Submodule.span ℝ (divisorForms d (seedP Z)) := by
    have h := Submodule.smul_mem (Submodule.span ℝ (divisorForms d (seedP Z))) d
      (Submodule.subset_span (show _ ∈ divisorForms d (seedP Z) from isDivisorForm_formIm hd Z))
    rwa [smul_smul, mul_inv_cancel₀ hd.ne', one_smul] at h
  have hMix : formMix 2 ∈ Submodule.span ℝ (divisorForms d (seedP Z)) := by
    have h := Submodule.smul_mem (Submodule.span ℝ (divisorForms d (seedP Z))) (Real.sqrt d)
      (Submodule.subset_span (show _ ∈ divisorForms d (seedP Z) from isDivisorForm_formMix hd Z))
    rwa [smul_smul, mul_inv_cancel₀ hs, one_smul] at h
  have hR : formRe 2 - formIm 2 ∈ Submodule.span ℝ (divisorForms d (seedP Z)) := by
    have e : formRe 2 - formIm 2 = formRe 2 + (-1 : ℝ) • formIm 2 := by
      ext x y
      simp [sub_eq_add_neg]
    rw [e]
    exact Submodule.add_mem _ hRe (Submodule.smul_mem _ _ hIm)
  rw [weilRe_two_eq, weilIm_two_eq]
  exact ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ (formWedge_mem_divisorProducts hR hR)
      (formWedge_mem_divisorProducts hMix hMix)),
    Submodule.smul_mem _ _ (Submodule.add_mem _ (formWedge_mem_divisorProducts hR hMix)
      (formWedge_mem_divisorProducts hMix hR))⟩

/-- The Hodge classes at a member, as a real subspace. -/
def hodgeClasses {p q : ℕ} (P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :
    Submodule ℝ (WClass p q) where
  carrier := {φ | IsHodgeAt P φ}
  add_mem' {φ ψ} hφ hψ θ v := by simp only [Pi.add_apply, hφ θ v, hψ θ v]
  zero_mem' θ v := rfl
  smul_mem' c φ hφ θ v := by simp only [Pi.smul_apply, hφ θ v]

/-- **Products of divisor classes are Hodge classes**, at every invertible member. -/
theorem divisorProducts_le_hodge {d : ℝ} {P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ}
    (hP : IsUnit P.det) : divisorProducts d P ≤ hodgeClasses P := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨E, hE, F, hF, rfl⟩ θ v
  have hEc := (isRiemannType_iff_circle (Jreal P) (Jreal_Jreal hP) E).2 hE.2.1 θ
  have hFc := (isRiemannType_iff_circle (Jreal P) (Jreal_Jreal hP) F).2 hF.2.1 θ
  simp only [formWedge, hEc, hFc]

/-- **The seed statement `hseed` at `k = 2`**: for any notion `Alg` of algebraic classes that
contains the products of divisor classes at the seed `seedP Z₀`, both Weil classes lie in
`Alg (seedP Z₀)`. -/
theorem hseed_two {d : ℝ} (hd : 0 < d) (Z₀ : SiegelUpperHalfSpace (Fin 2))
    {Alg : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ → Set (WClass 2 2)}
    (hAlg : (divisorProducts d (seedP Z₀) : Set (WClass 2 2)) ⊆ Alg (seedP Z₀)) :
    weilRe 2 2 ∈ Alg (seedP Z₀) ∧ weilIm 2 2 ∈ Alg (seedP Z₀) :=
  ⟨hAlg (weil_mem_divisorProducts hd Z₀).1, hAlg (weil_mem_divisorProducts hd Z₀).2⟩

/-- **The transport theorem on the family of Weil type, with the seed discharged** (`k = 2`). -/
theorem weil_algebraic_on_weilFamily_two {d : ℝ} (hd : 0 < d) (Z₀ : SiegelUpperHalfSpace (Fin 2))
    {Alg : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ → Set (WClass 2 2)}
    (hAlg : (divisorProducts d (seedP Z₀) : Set (WClass 2 2)) ⊆ Alg (seedP Z₀))
    (hRe : SemiregularTransport d (seedForm d 2) (weilFamily 2) Alg (weilRe 2 2))
    (hIm : SemiregularTransport d (seedForm d 2) (weilFamily 2) Alg (weilIm 2 2))
    {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W ∈ WeilHalfSpace 2) :
    weilRe 2 2 ∈ Alg (weilP W) ∧ weilIm 2 2 ∈ Alg (weilP W) :=
  weil_algebraic_on_weilFamily hd Z₀ (hseed_two hd Z₀ hAlg) hRe hIm hW

/-- The same on the family of seeds. -/
theorem weil_algebraic_on_seedFamily_two {d : ℝ} (hd : 0 < d) (Z₀ : SiegelUpperHalfSpace (Fin 2))
    {Alg : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ → Set (WClass 2 2)}
    (hAlg : (divisorProducts d (seedP Z₀) : Set (WClass 2 2)) ⊆ Alg (seedP Z₀))
    (hRe : SemiregularTransport d (seedForm d 2) (seedFamily 2) Alg (weilRe 2 2))
    (hIm : SemiregularTransport d (seedForm d 2) (seedFamily 2) Alg (weilIm 2 2))
    (Z : SiegelUpperHalfSpace (Fin 2)) :
    weilRe 2 2 ∈ Alg (seedP Z) ∧ weilIm 2 2 ∈ Alg (seedP Z) :=
  weil_algebraic_on_seedFamily hd Z₀ (hseed_two hd Z₀ hAlg) hRe hIm Z

/-- **Witness**: the hypotheses of `weil_algebraic_on_weilFamily_two` hold together, for the
Hodge classes in place of `Alg`. -/
theorem weilFamily_two_hypotheses_hold {d : ℝ} (Z₀ : SiegelUpperHalfSpace (Fin 2)) :
    ∃ Alg : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ → Set (WClass 2 2),
      (divisorProducts d (seedP Z₀) : Set (WClass 2 2)) ⊆ Alg (seedP Z₀) ∧
      SemiregularTransport d (seedForm d 2) (weilFamily 2) Alg (weilRe 2 2) ∧
      SemiregularTransport d (seedForm d 2) (weilFamily 2) Alg (weilIm 2 2) :=
  ⟨fun P => {φ | IsHodgeAt P φ}, divisorProducts_le_hodge (isUnit_det_seedP Z₀),
    semiregularTransport_hodge _ _ _ _, semiregularTransport_hodge _ _ _ _⟩

end Seed

end TauTrack.HodgeSeed
