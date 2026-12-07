import TauTrack.Braiding.LevelTwoJoint
import TauTrack.S73.LevelTwoAtkinLehner

/-!
# The Fricke involution on the theta side

The scalar form `Θ = Θ_Q(0) + Θ_Q(h)` of `HurwitzGammaZero` is the `Q`-weighted theta series of
`M = √2 𝒪`, the Hurwitz order with twice its norm form (`Q = P₄ ∘ Hopf`). Its Fricke sign comes
from the lattice alone:

* `covolume_quatLattice`, `dualEquiv`: `√2 ℤ⁴` has covolume `4` and dual `ℤ⁴/√2`.
* `tsum_quatQ_S_smul`: **Poisson summation** for each `Q`-weighted coset, weight `2 + 8 = 10`.
* `thetaQ_S_smul_dual`: `Θ(−1/τ) = −(τ¹⁰/4) ∑_{m ∈ (√2ℤ⁴)^∨} (1 + e(⟪h, m⟫)) Q(m) e^{πiτ‖m‖²}`;
  the factor `1 + e(⟪h, m⟫)` cuts the dual down to `M^∨ = D₄/√2`.
* `frk`, `quatQ_psiR`: **the similarity `(1 + i)/2`** maps `M` onto `M^∨`, halving norms, and
  `Q((1 + i)y/2) = Q(y)/16`: on the Hopf image it is a quarter turn about an axis, under which the
  octahedral harmonic `P₄` is invariant. So `M` is `2`-modular.
* `thetaQ_S_smul`: **`Θ(−1/τ) = −(τ¹⁰/32) Θ(τ/2)`**.
* `thetaQ_fricke`: **`Θ(−1/(2z)) = −32 z¹⁰ Θ(z)`**, the Fricke sign `w₂ = −1`.
* `f2_fricke_of_theta`: with `Θ = 768 f₂` (`LevelTwoJoint`), S73's transformation
  `f₂(−1/(2z)) = −32 z¹⁰ f₂(z)` follows from the lattice, with no eta or `E₂` transformation.
* `W2_f2_of_theta`, `coeff_f2_two_of_theta`: S73's normalized Fricke operator acts on `f₂` by `−1`
  (`LevelTwoAtkinLehner`, imported read-only), and Atkin–Lehner's `a₂ = −2⁴w₂` then gives
  `a₂ = 16`, the coefficient that the Euler factor `(1 − 2^{4−s})⁻¹` of the lift also gives.

The sign is `(τ/i)¹⁰ = −τ¹⁰`, weight `10 ≡ 2 (mod 4)`, times `+1` from the invariance of `Q` under
`(1 + i)/√2`; the root number `i¹⁰ w₂ = +1` of `LevelTwoNewform.frickeCompletedL_f2_ten_sub` is the
second factor alone.

Classical: Hecke (1940) and Schoeneberg (1939) for the inversion of harmonic theta series;
Quebbemann (1995) for modular lattices, `D₄` being `2`-modular; Hurwitz (1919) for the order and
its two-sided ideal `(1 + i)𝒪`. TauCeti's `ZLattice.thetaSeries_slash_frickeGL` is the plain
(`Q = 1`) form of the same step. No novelty is claimed.
-/

open Complex Module
open UpperHalfPlane hiding I
open scoped Real RealInnerProductSpace Pointwise

namespace TauTrack.Braiding.HurwitzFricke

open TauCeti ZLattice Submodule HurwitzTheta HarmonicTheta HurwitzGammaZero

local notation "E4" => EuclideanSpace ℝ (Fin 4)

local instance : NeZero √(2 : ℝ) := ⟨Real.sqrt_ne_zero'.mpr two_pos⟩

/-! ### The dual of `√2 ℤ⁴` is `ℤ⁴/√2` -/

theorem hurVec_mem_dual (k : Fin 4 → ℤ) : hurVec k ∈ dual quatLattice := by
  rw [mem_dual]
  intro y hy
  obtain ⟨m, rfl⟩ : ∃ m, quatVec m = y := by
    obtain ⟨m, hm⟩ := quatEquiv.surjective ⟨y, hy⟩
    exact ⟨m, congrArg Subtype.val hm⟩
  refine ⟨∑ j, k j * m j, ?_⟩
  have h2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hurVec_apply, quatVec_apply]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp

theorem exists_hurVec_eq {x : E4} (hx : x ∈ dual quatLattice) : ∃ k, hurVec k = x := by
  rw [mem_dual] at hx
  choose m hm using fun j : Fin 4 ↦ hx _ (quatVec_mem (Pi.single j 1))
  refine ⟨m, ?_⟩
  have h2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  ext j
  have h := hm j
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, quatVec_apply,
    Pi.single_apply] at h
  rw [hurVec_apply, ← h]
  simp

theorem hurVec_injective : Function.Injective hurVec := fun k k' h ↦ funext fun j ↦ by
  have := congrArg (fun x : E4 ↦ x j) h
  simpa [hurVec_apply, Real.sqrt_ne_zero'] using this

/-- `ℤ⁴ ≃ (√2 ℤ⁴)^∨`, `k ↦ k/√2`. -/
noncomputable def dualEquiv : (Fin 4 → ℤ) ≃ dual quatLattice :=
  Equiv.ofBijective (fun k ↦ ⟨hurVec k, hurVec_mem_dual k⟩)
    ⟨fun k k' h ↦ hurVec_injective (congrArg Subtype.val h), fun x ↦ by
      obtain ⟨k, hk⟩ := exists_hurVec_eq x.2
      exact ⟨k, Subtype.ext hk⟩⟩

theorem covolume_quatLattice : covolume quatLattice = 4 := by
  have h := covolume_smul (span ℤ (Set.range (EuclideanSpace.basisFun (Fin 4) ℝ))) (c := √2)
  rw [(isUnimodular_span_orthonormalBasis _).covolume_eq_one,
    finrank_euclideanSpace_fin, abs_of_pos (Real.sqrt_pos.mpr two_pos), mul_one,
    show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt zero_le_two] at h
  convert h using 1
  norm_num

/-! ### Poisson summation for `Q`-weighted cosets -/

local notation "uP" p => reV (termVec p)
local notation "vP" p => imV (termVec p)

theorem summable_dual_term (γ : E4) (τ : ℍ) (p : (Fin 3 × Bool) × Fin 6) :
    Summable fun m : dual quatLattice ↦ cexp (2 * π * I * ⟪γ, (m : E4)⟫) *
      (cform (uP p) (vP p) m ^ 8 * cexp (π * I * (‖(m : E4)‖ ^ 2 : ℝ) * τ)) := by
  have hs := summable_thetaCosetH_term (dual quatLattice) (uP p) (vP p) 8 0 τ
  simp only [zero_add] at hs
  refine (summable_norm_iff.mpr hs).of_norm_bounded fun m ↦ ?_
  rw [norm_mul]
  have : ‖cexp (2 * π * I * ⟪γ, (m : E4)⟫)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [this, one_mul]

theorem summable_quatQ_dual (γ : E4) (τ : ℍ) :
    Summable fun m : dual quatLattice ↦ cexp (2 * π * I * ⟪γ, (m : E4)⟫) *
      (quatQ m * cexp (π * I * (‖(m : E4)‖ ^ 2 : ℝ) * τ)) := by
  have e : (fun m : dual quatLattice ↦ cexp (2 * π * I * ⟪γ, (m : E4)⟫) *
      (quatQ m * cexp (π * I * (‖(m : E4)‖ ^ 2 : ℝ) * τ))) = fun m : dual quatLattice ↦
        ∑ p, termCoef p *
        (cexp (2 * π * I * ⟪γ, (m : E4)⟫) *
          (cform (uP p) (vP p) m ^ 8 * cexp (π * I * (‖(m : E4)‖ ^ 2 : ℝ) * τ))) := by
    funext m
    rw [quatQ_eq_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [e]
  exact summable_sum fun p _ ↦ (summable_dual_term γ τ p).mul_left _

/-- **Poisson summation for a `Q`-weighted coset of `√2 ℤ⁴`**: weight `2 + 8 = 10`,
covolume `4`. -/
theorem tsum_quatQ_S_smul (γ : E4) (τ : ℍ) :
    ∑' ℓ : quatLattice, quatQ (γ + ℓ) *
        cexp (π * I * (‖γ + (ℓ : E4)‖ ^ 2 : ℝ) * (ModularGroup.S • τ : ℍ)) =
      -(τ : ℂ) ^ 10 / 4 * ∑' m : dual quatLattice, cexp (2 * π * I * ⟪γ, (m : E4)⟫) *
        (quatQ m * cexp (π * I * (‖(m : E4)‖ ^ 2 : ℝ) * τ)) := by
  have e1 : (∑' ℓ : quatLattice, quatQ (γ + ℓ) *
      cexp (π * I * (‖γ + (ℓ : E4)‖ ^ 2 : ℝ) * (ModularGroup.S • τ : ℍ))) =
      ∑ p, termCoef p * thetaCosetH quatLattice (uP p) (vP p) 8 γ (ModularGroup.S • τ) := by
    simp only [thetaCosetH]
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun p _ ↦
      (summable_thetaCosetH_term quatLattice _ _ 8 γ _).mul_left _]
    refine tsum_congr fun ℓ ↦ ?_
    rw [quatQ_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  simp only [e1, thetaCosetH_S_smul quatLattice (isIsotropic_termVec _), covolume_quatLattice,
    finrank_euclideanSpace_fin]
  simp_rw [mul_left_comm (termCoef _)]
  rw [← Finset.mul_sum]
  congr 1
  · push_cast
    rw [show (4 : ℂ) / 2 = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]
    ring_nf
    rw [I_sq]
    ring
  · simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun p _ ↦ (summable_dual_term γ τ p).mul_left _]
    refine tsum_congr fun m ↦ ?_
    rw [quatQ_eq_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring

/-! ### The scalar form under `S` -/

/-- **`Θ(−1/τ)` as a sum over the dual**: the glue vector `h` turns the dual sum into the sum over
`(√2 𝒪)^∨`, the vectors `m` with `⟪h, m⟫ ∈ ℤ`. -/
theorem thetaQ_S_smul_dual (τ : ℍ) :
    thetaQ (ModularGroup.S • τ) = -(τ : ℂ) ^ 10 / 4 * ∑' m : dual quatLattice,
      (1 + cexp (2 * π * I * ⟪hvec, (m : E4)⟫)) *
        (quatQ m * cexp (π * I * (‖(m : E4)‖ ^ 2 : ℝ) * τ)) := by
  have e0 : (0 : latticeModule isEven_quatLattice) =
      latticeEquiv isEven_quatLattice (Submodule.Quotient.mk (0 : dual quatLattice)) := by
    rw [Submodule.Quotient.mk_zero, map_zero]
  rw [thetaQ_apply, e0, hClass, hurThetaVec_apply, hurThetaVec_apply]
  simp only [ZeroMemClass.coe_zero]
  rw [tsum_quatQ_S_smul, tsum_quatQ_S_smul, ← mul_add,
    ← (summable_quatQ_dual 0 τ).tsum_add (summable_quatQ_dual hvec τ)]
  refine congrArg (_ * ·) (tsum_congr fun m ↦ ?_)
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  ring

theorem inner_hvec_hurVec (k : Fin 4 → ℤ) : ⟪hvec, hurVec k⟫ = ((∑ j, k j : ℤ) : ℝ) / 2 := by
  have h2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  simp only [hvec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hurVec_apply,
    Pi.one_apply, Int.cast_one]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp
  rw [sqrt_two_sq]

theorem one_add_cexp_hvec (k : Fin 4 → ℤ) :
    1 + cexp (2 * π * I * ⟪hvec, hurVec k⟫) = if Even (∑ j, k j) then 2 else 0 := by
  rw [inner_hvec_hurVec]
  have : 2 * π * I * ((((∑ j, k j : ℤ) : ℝ) / 2 : ℝ) : ℂ) = (∑ j, k j : ℤ) * (π * I) := by
    push_cast
    ring
  rw [this, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
  split_ifs with h
  · rw [h.neg_one_zpow]
    norm_num
  · rw [(Int.not_even_iff_odd.mp h).neg_one_zpow]
    norm_num

/-! ### The `(1 + i)` similarity `√2 𝒪 → (√2 𝒪)^∨` -/

/-- Left multiplication by `1 + i` on doubled Hurwitz coordinates, halved:
`inl k ↦ (1 + i)k`, `inr k ↦ (1 + i)(k + ½(1, 1, 1, 1))`. Its image is `D₄`, the vectors with
even coordinate sum. -/
def frk : (Fin 4 → ℤ) ⊕ (Fin 4 → ℤ) → Fin 4 → ℤ
  | .inl k => ![k 0 - k 1, k 0 + k 1, k 2 - k 3, k 2 + k 3]
  | .inr k => ![k 0 - k 1, k 0 + k 1 + 1, k 2 - k 3, k 2 + k 3 + 1]

/-- The similarity `y ↦ (1 + i)y/2` of `ℝ⁴`, ratio `1/√2`. -/
noncomputable def psiR (y : E4) : E4 :=
  WithLp.toLp 2 ![(y 0 - y 1) / 2, (y 0 + y 1) / 2, (y 2 - y 3) / 2, (y 2 + y 3) / 2]

/-- **`Q` is invariant under the rotation `(1 + i)/√2`**: `Q((1 + i)y/2) = Q(y)/16`. The Hopf
image turns by a quarter about an axis, and `P₄` is octahedral. -/
theorem quatQ_psiR (y : E4) : quatQ (psiR y) = quatQ y / 16 := by
  simp only [quatQ, cubeP4, hopfE, psiR, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
    Fin.sum_univ_three]
  simp
  ring

theorem hurVec_frk (x : (Fin 4 → ℤ) ⊕ (Fin 4 → ℤ)) : hurVec (frk x) = psiR (hurVec (vOf x)) := by
  ext j
  fin_cases j <;> rcases x with k | k <;> simp [frk, psiR, hurVec_apply, vOf] <;> ring

theorem norm_sq_hurVec_frk (x : (Fin 4 → ℤ) ⊕ (Fin 4 → ℤ)) :
    ‖hurVec (frk x)‖ ^ 2 = ‖hurVec (vOf x)‖ ^ 2 / 2 := by
  rw [norm_sq_hurVec, norm_sq_hurVec]
  rcases x with k | k <;> simp [frk, vOf, Fin.sum_univ_four] <;> ring

theorem even_sum_frk (x : (Fin 4 → ℤ) ⊕ (Fin 4 → ℤ)) : Even (∑ j, frk x j) := by
  rcases x with k | k <;> simp only [frk, Fin.sum_univ_four] <;> simp
  · exact ⟨k 0 + k 2, by ring⟩
  · exact ⟨k 0 + k 2 + 1, by ring⟩

theorem frk_injective : Function.Injective frk := by
  rintro (k | k) (k' | k') h <;>
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp [frk] at h0 h1 h2 h3
    first
    | exact congrArg _ (funext fun j ↦ by fin_cases j <;> simp <;> omega)
    | omega

theorem exists_frk {k : Fin 4 → ℤ} (hk : Even (∑ j, k j)) : ∃ x, frk x = k := by
  rw [Fin.sum_univ_four, Int.even_iff] at hk
  rcases Int.emod_two_eq_zero_or_one (k 0 + k 1) with h | h
  · refine ⟨.inl ![(k 0 + k 1) / 2, (k 1 - k 0) / 2, (k 2 + k 3) / 2, (k 3 - k 2) / 2], ?_⟩
    funext j
    fin_cases j <;> simp [frk] <;> omega
  · refine ⟨.inr ![(k 0 + k 1 - 1) / 2, (k 1 - k 0 - 1) / 2, (k 2 + k 3 - 1) / 2,
      (k 3 - k 2 - 1) / 2], ?_⟩
    funext j
    fin_cases j <;> simp [frk] <;> omega

/-! ### The Fricke involution -/

open S73.LevelTwo (div2 coe_div2 frickeGL_two_smul)

/-- **`Θ(−1/τ) = −τ¹⁰/32 · Θ(τ/2)`**: Poisson summation on `√2 𝒪`, then the similarity
`(√2 𝒪)^∨ = ((1 + i)/2)·√2 𝒪`, under which `Q` is invariant. -/
theorem thetaQ_S_smul (τ : ℍ) :
    thetaQ (ModularGroup.S • τ) = -(τ : ℂ) ^ 10 / 32 * thetaQ (div2 τ) := by
  set G : (Fin 4 → ℤ) → ℂ := fun k ↦ (1 + cexp (2 * π * I * ⟪hvec, hurVec k⟫)) *
    (quatQ (hurVec k) * cexp (π * I * (‖hurVec k‖ ^ 2 : ℝ) * τ)) with hG
  have h1 : (∑' m : dual quatLattice, (1 + cexp (2 * π * I * ⟪hvec, (m : E4)⟫)) *
      (quatQ m * cexp (π * I * (‖(m : E4)‖ ^ 2 : ℝ) * τ))) = ∑' k, G k :=
    (dualEquiv.tsum_eq fun m : dual quatLattice ↦ (1 + cexp (2 * π * I * ⟪hvec, (m : E4)⟫)) *
      (quatQ m * cexp (π * I * (‖(m : E4)‖ ^ 2 : ℝ) * τ))).symm
  have hsupp : Function.support G ⊆ Set.range frk := by
    intro k hk
    rw [Function.mem_support, hG] at hk
    dsimp only at hk
    rw [one_add_cexp_hvec] at hk
    split_ifs at hk with h
    · exact exists_frk h
    · exact absurd (zero_mul _) hk
  have h3 (x : (Fin 4 → ℤ) ⊕ (Fin 4 → ℤ)) : G (frk x) = 1 / 8 * hurTerm (div2 τ) (vOf x) := by
    rw [hG]
    dsimp only
    simp only [one_add_cexp_hvec, even_sum_frk x, ↓reduceIte]
    rw [norm_sq_hurVec_frk, hurVec_frk, quatQ_psiR, hurTerm, coe_div2]
    push_cast
    ring_nf
  have h4 : thetaQ (div2 τ) = ∑' x, hurTerm (div2 τ) (vOf x) := by
    have hs := HasSum.sum (f := fun x ↦ hurTerm (div2 τ) (vOf x)) (hasSum_zero (div2 τ))
      (hasSum_hClass (div2 τ))
    rw [thetaQ_apply]
    exact hs.tsum_eq.symm
  rw [thetaQ_S_smul_dual, h1, ← frk_injective.tsum_eq hsupp, tsum_congr h3, tsum_mul_left, ← h4]
  ring

/-- **The Fricke involution on the theta side**: `Θ(−1/(2z)) = −32 z¹⁰ Θ(z)`, so `w₂ = −1`. -/
theorem thetaQ_fricke (z : ℍ) :
    thetaQ (TauCeti.frickeGL ℝ 2 • z) = -(32 * (z : ℂ) ^ 10) * thetaQ z := by
  obtain ⟨w, hw, hdiv, hS⟩ := frickeGL_two_smul z
  rw [hS, thetaQ_S_smul, hdiv, hw]
  ring

/-- **S73's Fricke sign from the lattice**: with `Θ = 768 f₂` (`LevelTwoJoint.thetaQ_eq`), the
transformation `f₂(−1/(2z)) = −32 z¹⁰ f₂(z)` of `LevelTwoNewform.f2_fricke` follows from
`thetaQ_fricke`, with no eta or `E₂` transformation. -/
theorem f2_fricke_of_theta (z : ℍ) :
    S73.LevelTwo.f2 (TauCeti.frickeGL ℝ 2 • z) = -(32 * (z : ℂ) ^ 10) * S73.LevelTwo.f2 z := by
  have h := thetaQ_fricke z
  have e (w : ℍ) : thetaQ w = 768 * S73.LevelTwo.f2 w := by
    rw [LevelTwoJoint.thetaQ_eq]
    rfl
  rw [e, e] at h
  have h768 : (768 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h768
  linear_combination h

/-- **`W₂ f₂ = −f₂` from the lattice**: S73's normalized Fricke operator (`LevelTwoAtkinLehner`)
acts on `f₂` by the sign of `thetaQ_fricke`. -/
theorem W2_f2_of_theta : S73.LevelTwo.W2 S73.LevelTwo.f2 =
    (-1 : ℂ) • S73.LevelTwo.toΓ₁ S73.LevelTwo.f2 := by
  apply DFunLike.ext
  intro u
  have h := S73.LevelTwo.W2_apply S73.LevelTwo.f2 u
  rw [f2_fricke_of_theta] at h
  have hu : 32 * (u : ℂ) ^ 10 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (UpperHalfPlane.ne_zero u))
  apply mul_left_cancel₀ hu
  change _ = 32 * (u : ℂ) ^ 10 * ((-1 : ℂ) * S73.LevelTwo.f2 u)
  linear_combination h

/-- **`a₂(f₂) = 16` three ways**: the lattice's Fricke sign with Atkin–Lehner's `a₂ = −2⁴w₂`
(S73's `atkinLehner_coeff_two`) agrees with the Euler factor `(1 − 2^{4−s})⁻¹` of the lift. -/
theorem coeff_f2_two_of_theta :
    (UpperHalfPlane.qExpansion 1 S73.LevelTwo.f2).coeff 2 = 16 ∧
      (UpperHalfPlane.qExpansion 1 S73.LevelTwo.f2).coeff 2 = S73.LevelTwo.aLift 2 := by
  have h := S73.LevelTwo.atkinLehner_coeff_two S73.LevelTwo.f2 (-1) W2_f2_of_theta
    S73.LevelTwo.coeff_f2_one
  refine ⟨by rw [h]; norm_num, LevelTwoJoint.coeff_f2 2⟩

end TauTrack.Braiding.HurwitzFricke
