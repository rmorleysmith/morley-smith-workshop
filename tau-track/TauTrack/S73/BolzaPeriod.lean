import TauTrack.S73.GenusTwoCurve
import TauCeti.Analysis.Complex.SiegelUpperHalfSpace

/-!
# The period matrix of `(E × E, L₂)` and the non-vanishing of `χ₁₀`

S73 (`docs/S73-PLAN.md` §8.20). `GenusTwoCurve.lean` found on `A = E × E`, `E = ℂ/ℤ[√−2]`, a
principal polarisation `L₂` meeting every elliptic curve evenly. Here its period matrix.

**The Riemann form.** `riemannForm u v = L₂ · (u ∧ v)` on `H₁(A) = ℤ⁴`, with Gram matrix `gramE`
of determinant `1` (`det_gramE`: principal). `riemannForm_W_even`: `E(u, √−2·u) = L₂ · C_u` is
even.

**A symplectic basis.** `basisP`: `a₁ = (1 + √−2, √−2)`, `a₂ = (1, √−2)`, `b₁ = (1, 1)` (the
diagonal), `b₂ = (−√−2, 1)`, with `basisPᵀ E basisP = J` (`basisP_symplectic`, Mathlib's `J`) and
integral inverse `basisQ`.

**The period matrix.** With `√−2 ↦ ω = i√2` (`embed`, `embed_W`), the `b`-periods `bPer` and the
`a`-periods `aPer` satisfy **`bPer · Ω = aPer`** (`bPer_mul_Ω`, `det_bPer = 1 + ω ≠ 0`) for
`Ω = (1/3) [[1 + 2ω, −1 + ω], [−1 + ω, 1 + 2ω]]`, and **`Ω_mem`: `Ω` lies in TauCeti's Siegel
upper half-space**. So `bPer⁻¹` carries `ℤ[√−2]² ⊂ ℂ²` onto `ℤ² + Ωℤ²`, `aᵢ ↦ Ωeᵢ`, `bᵢ ↦ eᵢ`,
TauCeti's period map `(a, b) ↦ Ωa + b`.

**An automorphism of order eight.** `gBolza = [[0, 1], [1, √−2]]` preserves `H₂`
(`gBolza_H₂`), so `L₂` (`act_realifyD_gBolza`), and `gBolza⁴ = −1`. In the basis it is
`bolzaLattice` (`realifyD_gBolza_basisP`), the inverse transpose of **`bolzaSymp ∈ Sp₄(ℤ)`, of
order eight, with `bolzaSymp · Ω = Ω`** (`siegelAction_bolzaSymp`): TauCeti's lattice action
`M⁻ᵀ` of the fixed point.

**`χ₁₀`.** `not_stable_plane`: **if `E(u, v) = 1`, the plane `span(u, v)` is not stable under
`√−2`**. In a symplectic basis `(a, b)` with `M · Ω = diag(τ, τ′)`, `span(a₁, b₁)` is the complex
line `ℂe₁`, stable under every complex scalar; so no `Sp₄(ℤ)`-translate of `Ω` is diagonal
`[hand]`. `exists_stable_plane_productD`: for the product polarisation `(1, 0), (√−2, 0)` is such
a plane.

Reading. `χ₁₀` vanishes exactly on the `Sp₄(ℤ)`-orbit of the diagonal (Igusa `[memory]`; its
order-two vanishing there is §7.1), so `χ₁₀(Ω) ≠ 0`; numerically `χ₁₀(Ω) ≈ −4.43·10⁻⁵ − 5.72·10⁻⁶ i`
and all ten even theta constants have `|θ| > 0.88` (`[script]`). `Ω` is fixed by an element of
order eight of `Sp₄(ℤ)`; the genus-two curve with an automorphism of order eight is Bolza's
`y² = x⁵ − x` (Bolza 1887 `[memory]`).
-/

open TauTrack.S41.Wedge TauTrack.S73.GenusTwoCurve Matrix Complex

namespace TauTrack.S73.BolzaPeriod

/-! ## The Riemann form of `L₂` -/

/-- **The Riemann form** `E(u, v) = L₂ · (u ∧ v)` on `H₁(A) = ℤ⁴`. -/
def riemannForm (u v : Fin 4 → ℤ) : ℤ := pfPair L₂ (wedge u v)

/-- Its Gram matrix. -/
def gramE : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 2, 1, -1; -2, 0, 1, 2; -1, -1, 0, 2; 1, -2, -2, 0]

theorem riemannForm_eq (u v : Fin 4 → ℤ) : riemannForm u v = u ⬝ᵥ (gramE *ᵥ v) := by
  simp [riemannForm, L₂, nsClassD, φ₂, pfPair, wedge, gramE, dotProduct, mulVec,
    Fin.sum_univ_four]
  ring

/-- **`E` is unimodular**: `L₂` is principal. -/
theorem det_gramE : gramE.det = 1 := by
  simp [gramE, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  decide

theorem riemannForm_add_smul_right (u v w : Fin 4 → ℤ) (a b : ℤ) :
    riemannForm u (a • v + b • w) = a * riemannForm u v + b * riemannForm u w := by
  simp only [riemannForm_eq, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
    smul_eq_mul]

theorem riemannForm_add_smul_left (u v w : Fin 4 → ℤ) (a b : ℤ) :
    riemannForm (a • u + b • v) w = a * riemannForm u w + b * riemannForm v w := by
  simp only [riemannForm_eq, add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem riemannForm_self (u : Fin 4 → ℤ) : riemannForm u u = 0 := by
  rw [riemannForm_eq]
  simp [gramE, dotProduct, mulVec, Fin.sum_univ_four]
  ring

theorem riemannForm_swap (u v : Fin 4 → ℤ) : riemannForm v u = -riemannForm u v := by
  rw [riemannForm_eq, riemannForm_eq]
  simp [gramE, dotProduct, mulVec, Fin.sum_univ_four]
  ring

/-- Multiplication by `√−2` on `H₁(A) = ℤ⁴`. -/
def W : Matrix (Fin 4) (Fin 4) ℤ := realifyD (omegaD : Matrix (Fin 2) (Fin 2) (Zsqrtd (-2)))

theorem W_mulVec (u : Fin 4 → ℤ) : W *ᵥ u = ![-2 * u 1, u 0, -2 * u 3, u 2] := by
  funext k
  fin_cases k <;> simp [W, realifyD, omegaD, mulVec, dotProduct, Fin.sum_univ_four]

theorem W_mulVec_W_mulVec (u : Fin 4 → ℤ) : W *ᵥ (W *ᵥ u) = (-2 : ℤ) • u := by
  rw [W_mulVec, W_mulVec]
  funext k
  fin_cases k <;> simp

theorem eq_vecD (u : Fin 4 → ℤ) : u = vecD (⟨u 0, u 1⟩ : Zsqrtd (-2)) ⟨u 2, u 3⟩ := by
  funext k
  fin_cases k <;> rfl

/-- `E(u, √−2·u) = L₂ · C_u`, the degree of the curve through `u`. -/
theorem riemannForm_W (u : Fin 4 → ℤ) :
    riemannForm u (W *ᵥ u) = qL ((⟨u 0, u 1⟩ : Zsqrtd (-2)), (⟨u 2, u 3⟩ : Zsqrtd (-2))) := by
  have hW : W *ᵥ u = vecD (Zsqrtd.sqrtd * (⟨u 0, u 1⟩ : Zsqrtd (-2)))
      (Zsqrtd.sqrtd * (⟨u 2, u 3⟩ : Zsqrtd (-2))) := by
    rw [W_mulVec]
    funext k
    fin_cases k <;> simp [vecD]
  rw [hW, riemannForm, qL, curveClassD]
  dsimp only
  rw [← eq_vecD u]

/-- **`E(u, √−2·u)` is even.** -/
theorem riemannForm_W_even (u : Fin 4 → ℤ) : Even (riemannForm u (W *ᵥ u)) := by
  rw [riemannForm_W]
  exact pfPair_L₂_curveClassD_even _ _

/-! ## No complex plane is a hyperbolic plane of `E` -/

/-- **If `E(u, v) = 1`, then `span(u, v)` is not stable under `√−2`.** -/
theorem not_stable_plane {u v : Fin 4 → ℤ} (huv : riemannForm u v = 1) {α β γ δ : ℤ}
    (hu : W *ᵥ u = α • u + β • v) (hv : W *ᵥ v = γ • u + δ • v) : False := by
  have hvu : riemannForm v u = -1 := by rw [riemannForm_swap, huv]
  have hβ : riemannForm u (W *ᵥ u) = β := by
    rw [hu, riemannForm_add_smul_right, riemannForm_self, huv]
    ring
  have hγ : riemannForm v (W *ᵥ v) = -γ := by
    rw [hv, riemannForm_add_smul_right, riemannForm_self, hvu]
    ring
  obtain ⟨b, hb⟩ := riemannForm_W_even u
  obtain ⟨c, hc⟩ := riemannForm_W_even v
  have hWW : W *ᵥ (W *ᵥ u) = (α * α + β * γ) • u + (α * β + β * δ) • v := by
    rw [hu, mulVec_add, mulVec_smul, mulVec_smul, hu, hv]
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have key : riemannForm (W *ᵥ (W *ᵥ u)) v = α * α + β * γ := by
    rw [hWW, riemannForm_add_smul_left, huv, riemannForm_self]
    ring
  rw [W_mulVec_W_mulVec, show ((-2 : ℤ) • u) = (-2 : ℤ) • u + (0 : ℤ) • v by simp,
    riemannForm_add_smul_left, huv, riemannForm_self] at key
  -- `α² + βγ = −2` with `β = 2b` and `γ = −2c`
  rw [hβ] at hb
  rw [hγ] at hc
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' α
  · have h4 : 4 * (m * m - b * c) = -2 := by linear_combination -key - γ * hb + 2 * b * hc
    omega
  · have h4 : 4 * (m * m + m - b * c) = -3 := by
      linear_combination -key - γ * hb + 2 * b * hc
    omega

/-- **For the product polarisation there is such a plane**: `u = (1, 0)`, `v = (√−2, 0)`. -/
theorem exists_stable_plane_productD :
    pfPair productD (wedge ![1, 0, 0, 0] ![0, 1, 0, 0]) = 1 ∧
      W *ᵥ ![1, 0, 0, 0] = (0 : ℤ) • ![1, 0, 0, 0] + (1 : ℤ) • ![0, 1, 0, 0] ∧
      W *ᵥ ![0, 1, 0, 0] = (-2 : ℤ) • ![1, 0, 0, 0] + (0 : ℤ) • ![0, 1, 0, 0] := by
  refine ⟨by simp [productD, nsClassD, pfPair, wedge], ?_, ?_⟩ <;>
  · rw [W_mulVec]
    funext k
    fin_cases k <;> simp

/-! ## A symplectic basis -/

/-- **The symplectic basis** `a₁ = (1 + √−2, √−2)`, `a₂ = (1, √−2)` | `b₁ = (1, 1)`,
`b₂ = (−√−2, 1)`, as columns. -/
def basisP : Matrix (Fin 4) (Fin 2 ⊕ Fin 2) ℤ :=
  fromCols !![1, 1; 1, 0; 0, 0; 1, 1] !![1, 0; 0, -1; 1, 1; 0, 0]

/-- **`E(aᵢ, bⱼ) = −δᵢⱼ`, `E(aᵢ, aⱼ) = E(bᵢ, bⱼ) = 0`**: Mathlib's `J = [[0, −1], [1, 0]]`. -/
theorem basisP_symplectic : basisPᵀ * gramE * basisP = J (Fin 2) ℤ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [basisP, gramE, J, Matrix.mul_apply, Fin.sum_univ_four]

/-- Its inverse. -/
def basisQ : Matrix (Fin 2 ⊕ Fin 2) (Fin 4) ℤ :=
  fromRows !![-1, 1, 1, 1; 1, -1, -1, 0] !![1, 0, 0, -1; -1, 0, 1, 1]

theorem basisQ_mul_basisP : basisQ * basisP = 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [basisP, basisQ, Matrix.mul_apply, Fin.sum_univ_four]

theorem basisP_mul_basisQ : basisP * basisQ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basisP, basisQ, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

/-! ## The period matrix -/

/-- `ω = i√2`, the image of `√−2`. -/
noncomputable def ω : ℂ := (Real.sqrt 2 : ℂ) * I

theorem ω_sq : ω ^ 2 = -2 := by
  rw [ω, mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  ring

theorem ω_re : ω.re = 0 := by simp [ω]

theorem ω_im : ω.im = Real.sqrt 2 := by simp [ω]

/-- `ℤ⁴ = ℤ[√−2]² → ℂ²`, `√−2 ↦ ω`. -/
noncomputable def embed (u : Fin 4 → ℤ) : Fin 2 → ℂ := ![u 0 + u 1 * ω, u 2 + u 3 * ω]

/-- **`√−2` acts as the complex scalar `ω`.** -/
theorem embed_W (u : Fin 4 → ℤ) : embed (W *ᵥ u) = ω • embed u := by
  rw [W_mulVec]
  funext k
  fin_cases k
  · simp [embed]
    linear_combination (-(u 1 : ℂ)) * ω_sq
  · simp [embed]
    linear_combination (-(u 3 : ℂ)) * ω_sq

/-- The `b`-periods: columns `b₁, b₂` in `ℂ²`. -/
noncomputable def bPer : Matrix (Fin 2) (Fin 2) ℂ :=
  of fun i j => embed (fun r => basisP r (.inr j)) i

/-- The `a`-periods: columns `a₁, a₂` in `ℂ²`. -/
noncomputable def aPer : Matrix (Fin 2) (Fin 2) ℂ :=
  of fun i j => embed (fun r => basisP r (.inl j)) i

/-- **The period matrix** `Ω = (1/3) [[1 + 2ω, −1 + ω], [−1 + ω, 1 + 2ω]]`. -/
noncomputable def Ω : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 + 2 * ω) / 3, (-1 + ω) / 3; (-1 + ω) / 3, (1 + 2 * ω) / 3]

/-- **`aPer = bPer · Ω`**: in the coordinates `bPer⁻¹`, `bᵢ ↦ eᵢ` and `aᵢ ↦ Ωeᵢ`. -/
theorem bPer_mul_Ω : bPer * Ω = aPer := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bPer, aPer, Ω, embed, basisP, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (-1 / 3 : ℂ) * ω_sq
  · linear_combination (-2 / 3 : ℂ) * ω_sq
  · ring
  · ring

theorem det_bPer : bPer.det = 1 + ω := by
  simp [bPer, embed, basisP, det_fin_two]

theorem det_bPer_ne_zero : bPer.det ≠ 0 := by
  rw [det_bPer]
  intro h
  have := congrArg Complex.re h
  simp [ω_re] at this

theorem Ω_transpose : Ωᵀ = Ω := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Ω]

theorem Ω_im : Ω.map Complex.im =
    !![2 * Real.sqrt 2 / 3, Real.sqrt 2 / 3; Real.sqrt 2 / 3, 2 * Real.sqrt 2 / 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Ω, ω_im]

/-- **`Ω` lies in the Siegel upper half-space.** -/
theorem Ω_mem : Ω ∈ TauCeti.SiegelUpperHalfSpace 2 := by
  refine ⟨Ω_transpose, ?_⟩
  rw [Ω_im]
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      simp only [not_or, not_not] at h
      exact hx (funext fun k => by fin_cases k <;> simp [h.1, h.2])
    have hq : 0 < x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
      rcases hx' with h | h
      · have := pow_pos (abs_pos.2 h) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
      · have := pow_pos (abs_pos.2 h) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]
    have e : star x ⬝ᵥ (!![2 * Real.sqrt 2 / 3, Real.sqrt 2 / 3; Real.sqrt 2 / 3,
        2 * Real.sqrt 2 / 3] *ᵥ x) = Real.sqrt 2 / 3 * (x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2) := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [e]
    positivity

/-! ## An automorphism of order eight -/

/-- **`gBolza = [[0, 1], [1, √−2]]`**, `(z, w) ↦ (w, z + √−2 w)`. -/
def gBolza : Matrix (Fin 2) (Fin 2) (Zsqrtd (-2)) := !![0, 1; 1, Zsqrtd.sqrtd]

theorem gBolza_H₂ : gBolza * H₂ * gBolza.conjTranspose = H₂ := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [gBolza, H₂, hermD, φ₂, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]

theorem gBolza_pow_four : gBolza ^ 4 = -1 := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [gBolza, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

/-- **`gBolza` preserves `L₂`.** -/
theorem act_realifyD_gBolza : act (realifyD gBolza) L₂ = L₂ := by
  rw [L₂, act_realifyD_nsClassD, ← H₂, gBolza_H₂]
  funext k
  fin_cases k <;> simp [H₂, hermD, nsClassD]

/-- `gBolza` in the basis `basisP`. -/
def bolzaLattice : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  fromBlocks !![1, 0; 0, 0] !![1, -1; 0, 1] !![-1, 0; 0, -1] !![0, 1; 1, -1]

theorem realifyD_gBolza_basisP : realifyD gBolza * basisP = basisP * bolzaLattice := by
  ext i j
  rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [realifyD, gBolza, basisP, bolzaLattice, Matrix.mul_apply, Fin.sum_univ_four,
      Fintype.sum_sum_type, Fin.sum_univ_two]

/-- **The symplectic matrix of the fixed point.** -/
def bolzaSymp : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  fromBlocks !![0, 1; 1, -1] !![1, 0; 0, 1] !![-1, 1; 0, -1] !![1, 0; 0, 0]

theorem bolzaSymp_mem : bolzaSymp ∈ symplecticGroup (Fin 2) ℤ := by
  rw [SymplecticGroup.mem_iff]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [bolzaSymp, J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

theorem bolzaSymp_pow_four : bolzaSymp ^ 4 = -1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [bolzaSymp, pow_succ, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- `bolzaLattice = bolzaSymp⁻ᵀ`, TauCeti's lattice action `siegelLatticeMap`. -/
theorem bolzaLattice_eq : bolzaLattice = bolzaSymp⁻¹ᵀ := by
  have h : bolzaSymp * bolzaLatticeᵀ = 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [bolzaSymp, bolzaLattice, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  rw [Matrix.inv_eq_right_inv h, transpose_transpose]

theorem siegelFactor_bolzaSymp :
    TauCeti.siegelFactor bolzaSymp Ω =
      !![(1 - ω) / 3, (2 + ω) / 3; (1 - ω) / 3, (-1 - 2 * ω) / 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.siegelFactor, bolzaSymp, Ω, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem siegelNumerator_bolzaSymp :
    TauCeti.siegelNumerator bolzaSymp Ω = Ω * TauCeti.siegelFactor bolzaSymp Ω := by
  rw [siegelFactor_bolzaSymp]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.siegelNumerator, bolzaSymp, Ω, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (1 / 3 : ℂ) * ω_sq
  · ring
  · linear_combination (1 / 3 : ℂ) * ω_sq
  · linear_combination (1 / 3 : ℂ) * ω_sq

theorem det_siegelFactor_bolzaSymp : (TauCeti.siegelFactor bolzaSymp Ω).det = -1 := by
  rw [siegelFactor_bolzaSymp, det_fin_two_of]
  linear_combination (1 / 3 : ℂ) * ω_sq

/-- **`Ω` is a fixed point of `bolzaSymp`**, an element of order eight of `Sp₄(ℤ)`. -/
theorem siegelAction_bolzaSymp : TauCeti.siegelAction bolzaSymp Ω = Ω := by
  rw [TauCeti.siegelAction, siegelNumerator_bolzaSymp]
  exact Matrix.mul_nonsing_inv_cancel_right _ _
    (by rw [det_siegelFactor_bolzaSymp]; exact isUnit_one.neg)

end TauTrack.S73.BolzaPeriod
