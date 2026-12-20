module

public import TauTrack.Braiding.HarmonicTheta
public import TauTrack.Braiding.ShimuraLift
public import TauTrack.Braiding.ShimuraRay

/-!
# The Hurwitz theta series of weight ten

The harmonic `Q = P₄ ∘ Hopf` of degree `8` on `ℝ⁴`, with `P₄` the cubic harmonic of degree `4`
and `Hopf(γ) = γiγ̄`, weights the theta vector of `√2 ℤ⁴` (four semions). This file proves:

* `cform_hopfE`, `quatQ_eq_sum`: **`Q` is a combination of thirty-six isotropic eighth powers.**
  Each `y_a ± i y_b` of `y = Hopf(x)` factors into two isotropic linear forms
  (`y₀ + iy₁ = (z − w̄)(z̄ + w)`, `y₁ + iy₂ = −2i zw` with `z = x₀ + ix₁`, `w = x₂ + ix₃`), and
  `(ℓ₁ℓ₂)⁴ = (1/280)(∑_{t⁴ = 1} (ℓ₁ + tℓ₂)⁸ − 4ℓ₁⁸ − 4ℓ₂⁸)` (`mul_pow_four_filter`).
* `hurThetaVec_mslash`: **the `Q`-weighted theta vector is a vector-valued modular form of
  weight `10` for `Mp₂(ℤ)`** with the Weil representation of `√2 ℤ⁴`, by
  `HarmonicTheta.sum_thetaVecH_mslash`.
* `hurThetaVec_zero`, `hurThetaVec_hClass`: the components at `0` and at the glue vector
  `h = (1, 1, 1, 1)/√2` are the sums over even and odd doubled coordinates, the Lipschitz and the
  non-Lipschitz Hurwitz quaternions.
* `hasSum_hurwitz`: **`Θ_Q(0) + Θ_Q(h) = 16 ∑_n (∑_{N(γ) = n} P₄(γiγ̄)) qⁿ`** over the Hurwitz
  order.
* `hasSum_shimuraLift`: **`Θ_Q(0) + Θ_Q(h) = 64 ∑ A(n) qⁿ`**, `A` the Shimura lift of the
  weight-`11/2` series `∑ b(n) qⁿ`, `b(n) = ∑_{|y|² = n} P₄(y)` (`ShimuraLift.sum_hur_eq_lift`).
* `hasSum_eulerProduct`: **the joint statement.** Given the `T(p²)` eigen-relations at odd
  primes (`ShimuraLift.HeckeRel`), `Θ_Q(0) + Θ_Q(h) = 768 ∑ a(n) qⁿ` with
  `∑ a(n) n^{−s} = (1 − 2^{4−s})⁻¹ ∏_{p odd} (1 − λ_p p^{−s} + p^{9−2s})⁻¹`. The relations are
  proved in `S73/JointHecke.lean` (`heckeRel_P4Z`), whose `joint_weight_ten` is this statement
  unconditionally.
* `hasSum_twLift`: **every square class gives the same series.** Under the same relations, for
  `t` free of odd squares the lift `A_t` of the class `t·□` (`ShimuraRay.twLift`) satisfies
  `768 ∑ A_t(n) qⁿ = b(t)(Θ_Q(0) + Θ_Q(h))`.

The sum `Θ(0) + Θ(h)` is the theta series of the overlattice `√2 · 𝒪 ≅ D₄` glued along the
isotropic class `h`; its invariance under `Γ₀(2)` as a scalar form is not derived here.

Credits: Schoeneberg (1939) and Hecke (1940) for harmonic theta series; Eichler (1955) for theta
series of quaternion orders; Niwa (1975) and Shintani (1975) for theta-integral constructions of
the Shimura and Shintani lifts; Ponomarev (1976) for ternary and quaternary theta series of
quaternion algebras; Hurwitz (1919) for the order; Hopf (1931). The theta-vector transformation
law is `HarmonicTheta.lean`, built on TauCeti's Weil representation.
-/

@[expose] public section

namespace TauTrack.Braiding.HurwitzTheta

open Complex Module
open TauTrack.Braiding.HarmonicTheta
open scoped Real RealInnerProductSpace

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ### Isotropic linear forms from complex coefficient vectors -/

/-- The real part of a complex coefficient vector, as a vector of `ℝ⁴`. -/
noncomputable def reV (c : Fin 4 → ℂ) : E4 := WithLp.toLp 2 fun j ↦ (c j).re

/-- The imaginary part of a complex coefficient vector, as a vector of `ℝ⁴`. -/
noncomputable def imV (c : Fin 4 → ℂ) : E4 := WithLp.toLp 2 fun j ↦ (c j).im

/-- The linear form `x ↦ ∑ c_j x_j`. -/
theorem cform_reV_imV (c : Fin 4 → ℂ) (x : E4) :
    cform (reV c) (imV c) x = ∑ j, c j * (x j : ℂ) := by
  rw [cform_apply]
  simp only [reV, imV, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_rhs => rw [← re_add_im (c j)]
  ring

/-- `u + iv` is isotropic exactly when `∑ c_j² = 0` for `c = u + iv`. -/
theorem isIsotropic_of_sum_sq {c : Fin 4 → ℂ} (h : ∑ j, c j ^ 2 = 0) :
    IsIsotropic (reV c) (imV c) := by
  have hre := congrArg re h
  have him := congrArg im h
  simp only [re_sum, im_sum, sq, mul_re, mul_im, zero_re, zero_im] at hre him
  refine ⟨?_, ?_⟩
  · simp only [reV, imV, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    exact hre
  · simp only [reV, imV, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have : ∑ x, ((c x).re * (c x).im + (c x).im * (c x).re) =
        2 * ∑ x, (c x).im * (c x).re := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith

theorem sum_sq_add_smul {a b : Fin 4 → ℂ} (ha : ∑ j, a j ^ 2 = 0) (hb : ∑ j, b j ^ 2 = 0)
    (hab : ∑ j, a j * b j = 0) (t : ℂ) : ∑ j, (a j + t * b j) ^ 2 = 0 := by
  have : ∑ j, (a j + t * b j) ^ 2 =
      ∑ j, a j ^ 2 + 2 * t * ∑ j, a j * b j + t ^ 2 * ∑ j, b j ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [this, ha, hb, hab]
  ring

/-- **The eighth-power filter**: `(ab)⁴ = (1/280)(∑_{t⁴ = 1} (a + tb)⁸ − 4a⁸ − 4b⁸)`. -/
theorem mul_pow_four_filter (a b : ℂ) :
    (a * b) ^ 4 = (1 / 280) * ((a + b) ^ 8 + (a + I * b) ^ 8 + (a + -1 * b) ^ 8 +
      (a + -I * b) ^ 8 - 4 * a ^ 8 - 4 * b ^ 8) := by
  linear_combination (-b ^ 2 * (I ^ 6 * b ^ 6 + 28 * I ^ 4 * a ^ 2 * b ^ 4 - I ^ 4 * b ^ 6 +
    70 * I ^ 2 * a ^ 4 * b ^ 2 - 28 * I ^ 2 * a ^ 2 * b ^ 4 + I ^ 2 * b ^ 6 + 28 * a ^ 6 -
    70 * a ^ 4 * b ^ 2 + 28 * a ^ 2 * b ^ 4 - b ^ 6) / 140) * I_sq

theorem sum_sq_comb {a b : Fin 4 → ℂ} (ha : ∑ j, a j ^ 2 = 0) (hb : ∑ j, b j ^ 2 = 0)
    (hab : ∑ j, a j * b j = 0) (α β : ℂ) : ∑ j, (a j * α + b j * β) ^ 2 = 0 := by
  have : ∑ j, (a j * α + b j * β) ^ 2 =
      α ^ 2 * ∑ j, a j ^ 2 + 2 * α * β * ∑ j, a j * b j + β ^ 2 * ∑ j, b j ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [this, ha, hb, hab]
  ring

/-! ### `P₄ ∘ Hopf` as a combination of isotropic eighth powers -/

/-- **The Hopf map** `ℝ⁴ → ℝ³`, `x ↦ γiγ̄` for `γ = x₀ + x₁i + x₂j + x₃k`. -/
noncomputable def hopfE (x : E4) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2, 2 * (x 0 * x 3 + x 1 * x 2),
    -2 * (x 0 * x 2 - x 1 * x 3)]

/-- **The harmonic `Q = P₄ ∘ Hopf` of degree eight** on `ℝ⁴`, with `P₄` normalised as
`5(y₁⁴ + y₂⁴ + y₃⁴) − 3‖y‖⁴` (`ShimuraLift.P4Z`). -/
noncomputable def quatQ (x : E4) : ℂ := 5 * cubeP4 (hopfE x)

/-- First factor of `y_a ± i y_b` (coefficients of a linear form in `x`). -/
def fac1 (q : Fin 3 × Bool) : Fin 4 → ℂ :=
  if q.2 then ![![1, I, -1, I], ![1, I, -I, -1], ![1, I, 0, 0]] q.1
  else ![![1, -I, -1, -I], ![1, I, I, 1], ![1, -I, 0, 0]] q.1

/-- Second factor of `y_a ± i y_b`. -/
def fac2 (q : Fin 3 × Bool) : Fin 4 → ℂ :=
  if q.2 then ![![1, -I, 1, I], ![1, -I, -I, 1], ![0, 0, 1, I]] q.1
  else ![![1, I, 1, -I], ![1, -I, I, -1], ![0, 0, 1, -I]] q.1

/-- The constant `κ` in `y_a ± i y_b = κ ℓ₁ ℓ₂`. -/
def kap (q : Fin 3 × Bool) : ℂ := if q.1 = 2 then (if q.2 then -2 * I else 2 * I) else 1

/-- `ℓ(x) = ∑ c_j x_j`. -/
noncomputable def lin (c : Fin 4 → ℂ) (x : E4) : ℂ := ∑ j, c j * (x j : ℂ)

/-- **`y_a ± i y_b` factors over the Hopf map** into two isotropic linear forms, e.g.
`y₀ + iy₁ = (z − w̄)(z̄ + w)` and `y₁ + iy₂ = −2i zw` for `z = x₀ + ix₁`, `w = x₂ + ix₃`. -/
theorem cform_hopfE (q : Fin 3 × Bool) (x : E4) :
    cform (cubeU q) (cubeV q) (hopfE x) = kap q * lin (fac1 q) x * lin (fac2 q) x := by
  rw [cform_cube]
  obtain ⟨p, σ⟩ := q
  fin_cases p <;> cases σ <;>
    simp [hopfE, fac1, fac2, kap, lin, cubePair, Fin.sum_univ_four] <;>
    ring_nf <;> simp only [I_sq, I_pow_three] <;> ring_nf

theorem sum_sq_fac1 (q : Fin 3 × Bool) : ∑ j, fac1 q j ^ 2 = 0 := by
  obtain ⟨p, σ⟩ := q
  fin_cases p <;> cases σ <;> simp [fac1, Fin.sum_univ_four]

theorem sum_sq_fac2 (q : Fin 3 × Bool) : ∑ j, fac2 q j ^ 2 = 0 := by
  obtain ⟨p, σ⟩ := q
  fin_cases p <;> cases σ <;> simp [fac2, Fin.sum_univ_four]

theorem sum_fac1_fac2 (q : Fin 3 × Bool) : ∑ j, fac1 q j * fac2 q j = 0 := by
  obtain ⟨p, σ⟩ := q
  fin_cases p <;> cases σ <;> simp [fac1, fac2, Fin.sum_univ_four]

/-- The filter weights: terms `j = 0, 1, 2, 3` are `ℓ₁ + tℓ₂` with `t = 1, i, −1, −i`,
term `4` is `ℓ₁` and term `5` is `ℓ₂`. -/
def wα : Fin 6 → ℂ := ![1, 1, 1, 1, 1, 0]

def wβ : Fin 6 → ℂ := ![1, I, -1, -I, 0, 1]

def wγ : Fin 6 → ℂ := ![1, 1, 1, 1, -4, -4]

/-- The coefficient vectors of the thirty-six isotropic linear forms. -/
def termVec (p : (Fin 3 × Bool) × Fin 6) : Fin 4 → ℂ :=
  fun k ↦ fac1 p.1 k * wα p.2 + fac2 p.1 k * wβ p.2

/-- Their coefficients `κ⁴ γ_j / 560`. -/
noncomputable def termCoef (p : (Fin 3 × Bool) × Fin 6) : ℂ := kap p.1 ^ 4 / 560 * wγ p.2

theorem isIsotropic_termVec (p : (Fin 3 × Bool) × Fin 6) :
    IsIsotropic (reV (termVec p)) (imV (termVec p)) :=
  isIsotropic_of_sum_sq (sum_sq_comb (sum_sq_fac1 p.1) (sum_sq_fac2 p.1) (sum_fac1_fac2 p.1) _ _)

theorem lin_termVec (p : (Fin 3 × Bool) × Fin 6) (x : E4) :
    lin (termVec p) x = lin (fac1 p.1) x * wα p.2 + lin (fac2 p.1) x * wβ p.2 := by
  simp only [lin, termVec, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **`P₄ ∘ Hopf` is a combination of thirty-six isotropic eighth powers.** -/
theorem quatQ_eq_sum (x : E4) :
    quatQ x = ∑ p : (Fin 3 × Bool) × Fin 6,
      termCoef p * cform (reV (termVec p)) (imV (termVec p)) x ^ 8 := by
  rw [quatQ, cubeP4_eq_sum, Finset.mul_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun q ↦ ?_
  have hl : ∀ j, cform (reV (termVec (q, j))) (imV (termVec (q, j))) x =
      lin (fac1 q) x * wα j + lin (fac2 q) x * wβ j := fun j ↦ by
    rw [cform_reV_imV]
    exact lin_termVec (q, j) x
  simp only [hl, termCoef]
  rw [cform_hopfE, mul_assoc (kap q), mul_pow, mul_pow_four_filter]
  generalize lin (fac1 q) x = A
  generalize lin (fac2 q) x = B
  simp only [Fin.sum_univ_six, wα, wβ, wγ, Matrix.cons_val]
  ring

/-! ### The lattice `√2 ℤ⁴` and the weight-ten theta vector -/

section Lattice

open TauCeti ZLattice Submodule TauTrack.Braiding.Metaplectic
open scoped Pointwise UpperHalfPlane

local instance : NeZero √(2 : ℝ) := ⟨Real.sqrt_ne_zero'.mpr two_pos⟩

/-- `√2 ℤ⁴`: the Lipschitz quaternions with twice the norm form, an even lattice with
discriminant group `(ℤ/2)⁴`, four semions. -/
noncomputable abbrev quatLattice : Submodule ℤ E4 :=
  √2 • span ℤ (Set.range (EuclideanSpace.basisFun (Fin 4) ℝ))

theorem isEven_quatLattice : IsEven quatLattice :=
  isEven_sqrt_two_smul_span_orthonormalBasis _

noncomputable instance : Fintype (DiscriminantGroup quatLattice) :=
  have := isEven_quatLattice.isIntegral.finite_discriminantGroup
  Fintype.ofFinite _

/-- **The `Q`-weighted theta vector of `√2 ℤ⁴`**, `Q = P₄ ∘ Hopf`. -/
noncomputable def hurThetaVec : ℍ → latticeModule isEven_quatLattice → ℂ :=
  ∑ p : (Fin 3 × Bool) × Fin 6,
    termCoef p • thetaVecH isEven_quatLattice (reV (termVec p)) (imV (termVec p)) 8

/-- **The theta vector of `√2 ℤ⁴` weighted by `P₄ ∘ Hopf` is a vector-valued modular form of
weight `10` for `Mp₂(ℤ)`**, with the Weil representation of four semions: weight `2` from `ℤ⁴`
and `8` from the harmonic. -/
theorem hurThetaVec_mslash (g : Mp2Z) :
    mslash 20 (weilRep (latticeModule isEven_quatLattice)
      (isNondegenerate_latticeModule isEven_quatLattice)) g hurThetaVec = hurThetaVec := by
  have h := sum_thetaVecH_mslash isEven_quatLattice Finset.univ termCoef
    (fun p ↦ reV (termVec p)) (fun p ↦ imV (termVec p)) (fun p _ ↦ isIsotropic_termVec p) 8 g
  rwa [finrank_euclideanSpace_fin] at h

/-- **Every component is a `Q`-weighted coset sum**:
`Θ_Q(τ)(γ + L) = ∑_{ℓ ∈ L} Q(γ + ℓ) e^{πiτ‖γ + ℓ‖²}`. -/
theorem hurThetaVec_apply (τ : ℍ) (γ : dual quatLattice) :
    hurThetaVec τ (latticeEquiv isEven_quatLattice (Submodule.Quotient.mk γ)) =
      ∑' ℓ : quatLattice, quatQ ((γ : E4) + ℓ) *
        cexp (π * I * (‖(γ : E4) + (ℓ : E4)‖ ^ 2 : ℝ) * τ) := by
  have h0 (p : (Fin 3 × Bool) × Fin 6) :
      thetaVecH isEven_quatLattice (reV (termVec p)) (imV (termVec p)) 8 τ
        (latticeEquiv isEven_quatLattice (Submodule.Quotient.mk γ)) =
        thetaCosetH quatLattice (reV (termVec p)) (imV (termVec p)) 8 γ τ := by
    rw [thetaVecH, AddEquiv.symm_apply_apply, thetaClassH_mk]
  simp only [hurThetaVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h0, thetaCosetH]
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun p _ ↦ ?_]
  · refine tsum_congr fun ℓ ↦ ?_
    rw [quatQ_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  · exact (summable_thetaCosetH_term quatLattice _ _ 8 γ τ).mul_left _

end Lattice

/-! ### Components on doubled Hurwitz coordinates -/

/-- The point `V/√2` of `ℝ⁴`: a Hurwitz quaternion `γ = V/2` in the lattice with norm `2N`. -/
noncomputable def hurVec (V : Fin 4 → ℤ) : E4 := WithLp.toLp 2 fun j ↦ (V j : ℝ) / √2

theorem hurVec_apply (V : Fin 4 → ℤ) (j : Fin 4) : hurVec V j = (V j : ℝ) / √2 := rfl

theorem sqrt_two_sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two

theorem norm_sq_hurVec (V : Fin 4 → ℤ) : ‖hurVec V‖ ^ 2 = (∑ j, (V j : ℝ) ^ 2) / 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, hurVec_apply, div_pow, sqrt_two_sq]

theorem hopfE_hurVec (V : Fin 4 → ℤ) :
    hopfE (hurVec V) = WithLp.toLp 2 fun i ↦ (HopfCount.hopfV V i : ℝ) / 2 := by
  have h2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  ext i
  fin_cases i <;>
    simp [hopfE, hurVec_apply, HopfCount.hopfV_apply] <;> field_simp <;> rw [sqrt_two_sq]; ring

/-- `Q(V/√2) = P₄(γiγ̄)/16` in doubled coordinates. -/
theorem quatQ_hurVec (V : Fin 4 → ℤ) :
    quatQ (hurVec V) = (ShimuraLift.P4Z (HopfCount.hopfV V) : ℂ) / 16 := by
  rw [quatQ, hopfE_hurVec, cubeP4, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, ShimuraLift.P4Z, Fin.sum_univ_three]
  push_cast
  ring

/-- On the doubled Hurwitz quaternions, `Q(V/√2) = 16 P₄(γiγ̄)`. -/
theorem quatQ_hurVec_of_mem {n : ℕ} {V : Fin 4 → ℤ} (hV : V ∈ HopfCount.hur n) :
    quatQ (hurVec V) = 16 * (ShimuraLift.P4Z (HopfCount.hopfH V) : ℂ) := by
  rw [quatQ_hurVec, HopfCount.hopfV_eq_four_smul (HopfCount.mem_hur.mp hV).1,
    ShimuraLift.P4Z_smul]
  push_cast
  ring

section Components

open TauCeti ZLattice Submodule TauTrack.Braiding.Metaplectic
open scoped Pointwise UpperHalfPlane

local instance : NeZero √(2 : ℝ) := ⟨Real.sqrt_ne_zero'.mpr two_pos⟩

/-- The point `√2 k` of `√2 ℤ⁴`. -/
noncomputable def quatVec (k : Fin 4 → ℤ) : E4 :=
  √2 • ∑ i, k i • EuclideanSpace.basisFun (Fin 4) ℝ i

theorem quatVec_apply (k : Fin 4 → ℤ) (j : Fin 4) : quatVec k j = √2 * k j := by
  simp [quatVec, Pi.single_apply]

theorem quatVec_mem (k : Fin 4 → ℤ) : quatVec k ∈ quatLattice :=
  smul_mem_pointwise_smul _ _ _ (sum_mem fun i _ ↦ zsmul_mem (subset_span (Set.mem_range_self i)) _)

/-- `ℤ⁴ ≃ √2 ℤ⁴`, `k ↦ √2 k`. -/
noncomputable def quatEquiv : (Fin 4 → ℤ) ≃ quatLattice :=
  Equiv.ofBijective (fun k ↦ ⟨quatVec k, quatVec_mem k⟩) ⟨fun k k' h ↦ funext fun j ↦ by
      have := congrArg (fun x : E4 ↦ x j) (Subtype.ext_iff.mp h)
      simpa [quatVec_apply, Real.sqrt_ne_zero'] using this,
    fun x ↦ by
      obtain ⟨ℓ, hℓ⟩ := x
      obtain ⟨m, hm, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hℓ
      obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).mp hm
      exact ⟨c, rfl⟩⟩

theorem quatEquiv_apply (k : Fin 4 → ℤ) : (quatEquiv k : E4) = quatVec k := rfl

theorem quatVec_eq_hurVec (k : Fin 4 → ℤ) : quatVec k = hurVec ((2 : ℤ) • k) := by
  have h2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  ext j
  rw [quatVec_apply, hurVec_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
  field_simp
  rw [sqrt_two_sq]
  ring

/-- `h = (1, 1, 1, 1)/√2`, the glue vector of the Hurwitz order. -/
noncomputable def hvec : E4 := hurVec 1

theorem hvec_add_quatVec (k : Fin 4 → ℤ) : hvec + quatVec k = hurVec ((2 : ℤ) • k + 1) := by
  have h2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  ext j
  simp only [hvec, PiLp.add_apply, hurVec_apply, quatVec_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Pi.one_apply, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
  field_simp
  rw [sqrt_two_sq]
  ring

theorem hvec_mem_dual : hvec ∈ dual quatLattice := by
  rw [mem_dual]
  intro y hy
  obtain ⟨k, rfl⟩ : ∃ k, quatVec k = y := by
    obtain ⟨k, hk⟩ := quatEquiv.surjective ⟨y, hy⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  refine ⟨∑ j, k j, ?_⟩
  have h2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hvec, hurVec_apply,
    quatVec_apply, Pi.one_apply, Int.cast_one]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp

/-- The class of `h` in the discriminant module: the odd Hurwitz quaternions. -/
noncomputable def hClass : latticeModule isEven_quatLattice :=
  latticeEquiv isEven_quatLattice (Submodule.Quotient.mk ⟨hvec, hvec_mem_dual⟩)

/-- **The `0`-component on even doubled coordinates**:
`Θ_Q(τ)(0) = ∑_{k ∈ ℤ⁴} Q(2k/√2) e^{πiτ‖2k/√2‖²}`, the Lipschitz part of the Hurwitz sum. -/
theorem hurThetaVec_zero (τ : ℍ) :
    hurThetaVec τ 0 = ∑' k : Fin 4 → ℤ, quatQ (hurVec ((2 : ℤ) • k)) *
      cexp (π * I * (‖hurVec ((2 : ℤ) • k)‖ ^ 2 : ℝ) * τ) := by
  have e : (0 : latticeModule isEven_quatLattice) =
      latticeEquiv isEven_quatLattice (Submodule.Quotient.mk (0 : dual quatLattice)) := by
    rw [Submodule.Quotient.mk_zero, map_zero]
  rw [e, hurThetaVec_apply, ← quatEquiv.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [ZeroMemClass.coe_zero, zero_add, quatEquiv_apply, quatVec_eq_hurVec]

/-- **The `h`-component on odd doubled coordinates**:
`Θ_Q(τ)(h) = ∑_{k ∈ ℤ⁴} Q((2k + 1)/√2) e^{πiτ‖(2k + 1)/√2‖²}`, the rest of the Hurwitz sum. -/
theorem hurThetaVec_hClass (τ : ℍ) :
    hurThetaVec τ hClass = ∑' k : Fin 4 → ℤ, quatQ (hurVec ((2 : ℤ) • k + 1)) *
      cexp (π * I * (‖hurVec ((2 : ℤ) • k + 1)‖ ^ 2 : ℝ) * τ) := by
  rw [hClass, hurThetaVec_apply, ← quatEquiv.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [quatEquiv_apply, hvec_add_quatVec]


/-! ### The `q`-expansion of `Θ_Q(0) + Θ_Q(h)` -/

/-- The term `Q(V/√2) e^{πiτ‖V/√2‖²}` of a doubled Hurwitz quaternion `V`. -/
noncomputable def hurTerm (τ : ℍ) (V : Fin 4 → ℤ) : ℂ :=
  quatQ (hurVec V) * cexp (π * I * (‖hurVec V‖ ^ 2 : ℝ) * τ)

theorem summable_coset (γ : E4) (τ : ℍ) :
    Summable fun ℓ : quatLattice ↦
      quatQ (γ + ℓ) * cexp (π * I * (‖γ + (ℓ : E4)‖ ^ 2 : ℝ) * τ) := by
  have e : (fun ℓ : quatLattice ↦ quatQ (γ + ℓ) * cexp (π * I * (‖γ + (ℓ : E4)‖ ^ 2 : ℝ) * τ)) =
      fun ℓ : quatLattice ↦ ∑ p : (Fin 3 × Bool) × Fin 6, termCoef p *
        (cform (reV (termVec p)) (imV (termVec p)) (γ + (ℓ : E4)) ^ 8 *
          cexp (π * I * (‖γ + (ℓ : E4)‖ ^ 2 : ℝ) * τ)) := by
    funext ℓ
    rw [quatQ_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [e]
  exact summable_sum fun p _ ↦ (summable_thetaCosetH_term quatLattice _ _ 8 γ τ).mul_left _

theorem hasSum_zero (τ : ℍ) :
    HasSum (fun k : Fin 4 → ℤ ↦ hurTerm τ ((2 : ℤ) • k)) (hurThetaVec τ 0) := by
  have hs : Summable fun k : Fin 4 → ℤ ↦ hurTerm τ ((2 : ℤ) • k) := by
    have := (quatEquiv.summable_iff).mpr (summable_coset 0 τ)
    simpa [Function.comp_def, quatEquiv_apply, quatVec_eq_hurVec, hurTerm] using this
  rw [hurThetaVec_zero]
  exact hs.hasSum

theorem hasSum_hClass (τ : ℍ) :
    HasSum (fun k : Fin 4 → ℤ ↦ hurTerm τ ((2 : ℤ) • k + 1)) (hurThetaVec τ hClass) := by
  have hs : Summable fun k : Fin 4 → ℤ ↦ hurTerm τ ((2 : ℤ) • k + 1) := by
    have := (quatEquiv.summable_iff).mpr (summable_coset hvec τ)
    simpa [Function.comp_def, quatEquiv_apply, hvec_add_quatVec, hurTerm] using this
  rw [hurThetaVec_hClass]
  exact hs.hasSum

/-- Even and odd doubled coordinates: `inl k ↦ 2k`, `inr k ↦ 2k + 1`. -/
def vOf : (Fin 4 → ℤ) ⊕ (Fin 4 → ℤ) → Fin 4 → ℤ :=
  Sum.elim (fun k ↦ (2 : ℤ) • k) (fun k ↦ (2 : ℤ) • k + 1)

/-- The norm `N(γ) = ‖V‖²/4`. -/
def nOf (x : (Fin 4 → ℤ) ⊕ (Fin 4 → ℤ)) : ℕ := ((∑ j, vOf x j ^ 2) / 4).toNat

theorem sum_sq_vOf (x : (Fin 4 → ℤ) ⊕ (Fin 4 → ℤ)) :
    ∃ m : ℤ, 0 ≤ m ∧ ∑ j, vOf x j ^ 2 = 4 * m := by
  rcases x with k | k
  · refine ⟨∑ j, k j ^ 2, Finset.sum_nonneg fun j _ ↦ sq_nonneg _, ?_⟩
    simp only [vOf, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    ring
  · refine ⟨∑ j, (k j ^ 2 + k j) + 1, ?_, ?_⟩
    · have : ∀ j, 0 ≤ k j ^ 2 + k j := fun j ↦ by nlinarith [sq_nonneg (k j)]
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ this j
      omega
    · simp only [vOf, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
        Fin.sum_univ_four]
      ring

theorem nOf_eq_iff {x : (Fin 4 → ℤ) ⊕ (Fin 4 → ℤ)} {n : ℕ} :
    nOf x = n ↔ ∑ j, vOf x j ^ 2 = 4 * (n : ℤ) := by
  obtain ⟨m, hm, h⟩ := sum_sq_vOf x
  rw [nOf, h]
  omega

theorem vOf_mem_hur {x : (Fin 4 → ℤ) ⊕ (Fin 4 → ℤ)} {n : ℕ} (h : nOf x = n) :
    vOf x ∈ HopfCount.hur n := by
  rw [HopfCount.mem_hur]
  refine ⟨?_, nOf_eq_iff.mp h⟩
  rcases x with k | k <;> simp [vOf]

theorem vOf_injective : Function.Injective vOf := by
  rintro (k | k) (k' | k') h <;> simp only [vOf, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl (funext fun j ↦ by have := congrFun h j; simp at this; omega)
  · have := congrFun h 0; simp at this; omega
  · have := congrFun h 0; simp at this; omega
  · exact congrArg Sum.inr (funext fun j ↦ by have := congrFun h j; simp at this; omega)

theorem exists_vOf {n : ℕ} {V : Fin 4 → ℤ} (hV : V ∈ HopfCount.hur n) :
    ∃ x, nOf x = n ∧ vOf x = V := by
  rw [HopfCount.mem_hur] at hV
  obtain ⟨⟨h01, h12, h23⟩, hs⟩ := hV
  have hV' : ∀ x, vOf x = V → nOf x = n := fun x hx ↦ nOf_eq_iff.mpr (hx ▸ hs)
  rcases Int.emod_two_eq_zero_or_one (V 0) with h0 | h0
  · refine ⟨Sum.inl fun j ↦ V j / 2, hV' _ ?_, ?_⟩ <;>
    · funext j
      fin_cases j <;> simp [vOf] <;> omega
  · refine ⟨Sum.inr fun j ↦ V j / 2, hV' _ ?_, ?_⟩ <;>
    · funext j
      fin_cases j <;> simp [vOf] <;> omega

/-- The fibre `{x : N = n}` is the finite set `hur n` of doubled Hurwitz quaternions. -/
noncomputable def fibreEquiv (n : ℕ) : nOf ⁻¹' {n} ≃ {V // V ∈ HopfCount.hur n} :=
  Equiv.ofBijective (fun x ↦ ⟨vOf x, vOf_mem_hur x.2⟩)
    ⟨fun x y h ↦ Subtype.ext (vOf_injective (congrArg Subtype.val h)), fun V ↦ by
      obtain ⟨x, hx, e⟩ := exists_vOf V.2
      exact ⟨⟨x, hx⟩, Subtype.ext e⟩⟩

theorem hurTerm_of_mem {n : ℕ} {V : Fin 4 → ℤ} (hV : V ∈ HopfCount.hur n) (τ : ℍ) :
    hurTerm τ V = 16 * (ShimuraLift.P4Z (HopfCount.hopfH V) : ℂ) * cexp (2 * π * I * n * τ) := by
  rw [hurTerm, quatQ_hurVec_of_mem hV, norm_sq_hurVec]
  have hs := (HopfCount.mem_hur.mp hV).2
  have hs' : (∑ j, (V j : ℝ) ^ 2) = 4 * n := by exact_mod_cast hs
  rw [hs']
  congr 2
  push_cast
  ring

/-- **The `q`-expansion of the Hurwitz components.** The sum of the `0`- and `h`-components of
the weight-`10` theta vector is `16 ∑_n (∑_{N(γ) = n} P₄(γiγ̄)) qⁿ` over the Hurwitz order. -/
theorem hasSum_hurwitz (τ : ℍ) :
    HasSum (fun n : ℕ ↦ 16 * (∑ V ∈ HopfCount.hur n, (ShimuraLift.P4Z (HopfCount.hopfH V) : ℂ)) *
      cexp (2 * π * I * n * τ)) (hurThetaVec τ 0 + hurThetaVec τ hClass) := by
  have h := (HasSum.sum (f := fun x ↦ hurTerm τ (vOf x)) (hasSum_zero τ)
    (hasSum_hClass τ)).tsum_fiberwise nOf
  convert h using 2 with n
  rw [← (fibreEquiv n).symm.tsum_eq]
  change _ = ∑' V : {V // V ∈ HopfCount.hur n}, hurTerm τ (vOf ((fibreEquiv n).symm V))
  have e : ∀ V : {V // V ∈ HopfCount.hur n}, vOf ((fibreEquiv n).symm V) = V := fun V ↦
    congrArg Subtype.val ((fibreEquiv n).apply_symm_apply V)
  simp only [e]
  rw [Finset.tsum_subtype (HopfCount.hur n) (hurTerm τ), Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun V hV ↦ by rw [hurTerm_of_mem hV]


theorem sum_hur_zero : ∑ V ∈ HopfCount.hur 0, ShimuraLift.P4Z (HopfCount.hopfH V) = 0 := by
  refine Finset.sum_eq_zero fun V hV ↦ ?_
  have hs := (HopfCount.mem_hur.mp hV).2
  simp only [Fin.sum_univ_four, CharP.cast_eq_zero, mul_zero] at hs
  have h0 : V = 0 := by
    funext j
    fin_cases j <;> simp <;> nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2),
      sq_nonneg (V 3)]
  subst h0
  decide

/-- **The Shimura lift is a weight-ten form.** The `0`- and `h`-components of the weight-`10`
theta vector `hurThetaVec` add up to `64 ∑_n A(n) qⁿ`, where
`A(n) = ∑_{d ∣ n} χ₄(d) d⁴ b(n²/d²)` is the Shimura lift of the weight-`11/2` theta series
`∑ b(n) qⁿ`, `b(n) = ∑_{|y|² = n} P₄(y)`. -/
theorem hasSum_shimuraLift (τ : ℍ) :
    HasSum (fun n : ℕ ↦ 64 * (ShimuraLift.lift (ShimuraLift.cubeSum ShimuraLift.P4Z) n : ℂ) *
      cexp (2 * π * I * n * τ)) (hurThetaVec τ 0 + hurThetaVec τ hClass) := by
  convert hasSum_hurwitz τ using 2 with n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := congrArg (Int.cast : ℤ → ℂ) sum_hur_zero
    push_cast at this
    rw [this, ArithmeticFunction.map_zero]
    simp
  · have := congrArg (Int.cast : ℤ → ℂ) (ShimuraLift.sum_hur_eq_lift ShimuraLift.P4Z_smul hn)
    push_cast at this
    rw [this]
    ring

/-- **The joint statement, modular side.** If the theta series `∑ b(n) qⁿ` of `P₄` satisfies
the `T(p²)` eigen-relations with eigenvalues `λ_p` at every odd prime, the components `0 + h`
of the weight-`10` theta vector are `768 ∑ a(n) qⁿ`, `a` multiplicative with
`∑ a(n) n^{−s} = (1 − 2^{4−s})⁻¹ ∏_{p odd} (1 − λ_p p^{−s} + p^{9−2s})⁻¹`. -/
theorem hasSum_eulerProduct (lam : ℕ → ℤ)
    (hrel : ∀ p, p.Prime → p ≠ 2 →
      ShimuraLift.HeckeRel (ShimuraLift.cubeSum ShimuraLift.P4Z) p (lam p)) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ 768 * (ArithmeticFunction.eulerProduct (fun q : Nat.Primes ↦
      ArithmeticFunction.ofPowerSeries q (PowerSeries.invOfUnit
        (TauTrack.heckePoly (ShimuraLift.lamLift lam q) (ShimuraLift.cLift q)) 1)) n : ℂ) *
      cexp (2 * π * I * n * τ)) (hurThetaVec τ 0 + hurThetaVec τ hClass) := by
  convert hasSum_hurwitz τ using 2 with n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := congrArg (Int.cast : ℤ → ℂ) sum_hur_zero
    push_cast at this
    rw [this, ArithmeticFunction.map_zero]
    simp
  · have := congrArg (Int.cast : ℤ → ℂ)
      (ShimuraLift.hurwitz_eq_eulerProduct ShimuraLift.P4Z_smul lam hrel hn)
    push_cast at this
    rw [this, ShimuraLift.cubeSum_P4Z_one]
    push_cast
    ring

/-- **Every square class gives the Hurwitz theta series.** Given the `T(p²)` relations at odd
`p`, for every `t` with no odd square factor the lift of the class `t·□`,
`A_t(n) = ∑_{d ∣ n} χ_t(d)d⁴ b(tn²/d²)`, satisfies
`θ₀ + θ_h = (768/b(t)) ∑ A_t(n) qⁿ` (as `768 ∑ A_t(n)qⁿ = b(t)(θ₀ + θ_h)`). -/
theorem hasSum_twLift (lam : ℕ → ℤ)
    (hrel : ∀ p, p.Prime → p ≠ 2 →
      ShimuraLift.HeckeRel (ShimuraLift.cubeSum ShimuraLift.P4Z) p (lam p)) {t : ℕ}
    (ht : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ t) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ 768 * (ShimuraRay.twLift 4 (ShimuraLift.cubeSum ShimuraLift.P4Z) t n : ℂ) *
      cexp (2 * π * I * n * τ))
      (ShimuraLift.cubeSum ShimuraLift.P4Z t * (hurThetaVec τ 0 + hurThetaVec τ hClass)) := by
  convert (hasSum_shimuraLift τ).mul_left (ShimuraLift.cubeSum ShimuraLift.P4Z t : ℂ) using 1
  ext n
  have h := ShimuraRay.twLift_mul_eq 4 (ShimuraLift.cubeSum ShimuraLift.P4Z) t 16 lam
    (ShimuraLift.cubeSum_four_mul ShimuraLift.P4Z_smul) hrel ht n
  rw [ShimuraRay.twLift_four_one, ShimuraLift.cubeSum_P4Z_one] at h
  have h' := congrArg (Int.cast : ℤ → ℂ) h
  push_cast at h'
  linear_combination 64 * cexp (2 * π * I * n * τ) * h'

end Components

end TauTrack.Braiding.HurwitzTheta
