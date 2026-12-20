module

public import TauTrack.Braiding.HeatFourteen
public import TauTrack.Braiding.MetaplecticExamples

/-!
# The theta components of `φ_{10,1}` are `±η¹⁸` times the semion thetas

The index-one cusp form `φ_{10,1} = −η¹⁸ϑ²` has theta components (`HeatTenTwelve.compTen`)

  `h₁ = η¹⁸θ_{1,0}`,   `h₀ = −η¹⁸θ_{1,1}`,   `θ_{1,μ}(τ) = Σ_{p ≡ μ (2)} q^{p²/4}`,

where `θ_{1,μ}` is the Hub's coset theta `cosetTheta μ` (the theta vector of `√2ℤ`, whose `S`-law
is `Metaplectic.wordWeight_cosetTheta_S_smul_cpow` in semion form). The proof regroups the
expansion of `φ_{10,1}` over `(j, a, b)` (`PhiTenForm.hasSum_phiTen_triple`) along the line
`a + b + 1 = r`: there `4n − r² = 4j + 3 + (2a + 1 − r)²` and the coefficient is `−(−1)^r p_j`.

With `ϑ_{9}(η¹⁸) = 0` (from Mathlib's `logDeriv_eta_eq_E2`), the second-order equation
`ϑ_{23/2}ϑ_{19/2}h = (5/576)E₄h` of `HeatFourteen.serreC_serreC_compTen` becomes

  `ϑ_{5/2}ϑ_{1/2}θ_{1,μ} = (5/576)E₄θ_{1,μ}`,

the modular differential equation whose indicial roots for `θ/η` are `−1/24, 5/24`: central charge
`c = 1` and conformal weights `0, 1/4`, the characters of `SU(2)₁` (the semion).
-/

@[expose] public section

open Complex ModularForm
open scoped Real

namespace TauTrack.Braiding.SemionTheta

open Siegel Siegel.PlusSpace HeatTenTwelve HeatFourteen TauTrack.Hub.CodeTheta Metaplectic
  SerreHeat HeatIndex

/-! ## The line `a + b + 1 = r` -/

/-- The term `(j, a, r − 1 − a)` of the expansion of `φ_{10,1}`. -/
def lineIdx (r : ℤ) (y : ℕ × ℤ) : ℕ × ℤ × ℤ := (y.1, y.2, r - 1 - y.2)

theorem phiIdx_lineIdx (r : ℤ) (y : ℕ × ℤ) : (phiIdx (lineIdx r y)).2 = r := by
  simp only [phiIdx, lineIdx]
  ring

/-- The fibre of `phiIdx` over `(n, r)` is the line `a + b + 1 = r` cut at `n`. -/
def lineEquiv (n r : ℤ) :
    {y : ℕ × ℤ // (phiIdx (lineIdx r y)).1 = n} ≃ {x : ℕ × ℤ × ℤ // phiIdx x = (n, r)} where
  toFun y := ⟨lineIdx r y.1, Prod.ext y.2 (phiIdx_lineIdx r y.1)⟩
  invFun x := ⟨(x.1.1, x.1.2.1), by
    have h1 := congrArg Prod.fst x.2
    have h2 := congrArg Prod.snd x.2
    simp only [phiIdx] at h1 h2
    have hb : x.1.2.2 = r - 1 - x.1.2.1 := by omega
    simp only [phiIdx, lineIdx]
    rw [← hb]
    exact h1⟩
  left_inv y := rfl
  right_inv x := by
    have h2 := congrArg Prod.snd x.2
    simp only [phiIdx] at h2
    have hb : r - 1 - x.1.2.1 = x.1.2.2 := by omega
    refine Subtype.ext ?_
    simp only [lineIdx, hb]

theorem phiCoef_eq_line (n r : ℤ) :
    phiCoef n r =
      ∑' y : {y : ℕ × ℤ // (phiIdx (lineIdx r y)).1 = n}, phiKappa (lineIdx r y.1) := by
  rw [phiCoef, ← (lineEquiv n r).tsum_eq]
  rfl

/-! ## The coset theta on the line -/

theorem lineInj (r : ℤ) : Function.Injective fun a : ℤ ↦ 2 * a + 1 - r := fun a b h ↦ by
  simp only at h
  omega

theorem lineCast (r a : ℤ) : (((2 * a + 1 - r : ℤ)) : ZMod 2) = ((r + 1 : ℤ) : ZMod 2) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact ⟨r - a, by push_cast; ring⟩

/-- `Σ_a e^{πi(2a + 1 − r)²τ/2}`, the coset theta of `r + 1` (mod 2) as a sum over `a ∈ ℤ`. -/
noncomputable def lineTheta (r : ℤ) (τ : ℂ) : ℂ :=
  ∑' a : ℤ, cexp (π * I * ((((2 * a + 1 - r : ℤ)) : ℂ) ^ 2 / 2) * τ)

theorem cosetTheta_eq_lineTheta (r : ℤ) (τ : ℂ) :
    cosetTheta ((r + 1 : ℤ) : ZMod 2) τ = lineTheta r τ := by
  rw [cosetTheta, lineTheta, ← (lineInj r).tsum_eq]
  · refine tsum_congr fun a ↦ ?_
    simp only [lineCast r a, ite_true]
  · intro p hp
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hp
    obtain ⟨hp, -⟩ := hp
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hp
    obtain ⟨k, hk⟩ := hp
    exact ⟨r - k, by push_cast at hk; simp only; omega⟩

theorem summable_lineTerm (r : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun a : ℤ ↦ cexp (π * I * ((((2 * a + 1 - r : ℤ)) : ℂ) ^ 2 / 2) * τ) := by
  have h := (summable_ite_halfTerm (((r + 1 : ℤ)) : ZMod 2) ⟨τ, hτ⟩).comp_injective (lineInj r)
  refine h.congr fun a ↦ ?_
  simp only [Function.comp_apply, lineCast r a, ite_true]

/-! ## The line sums of `φ_{10,1}` -/

/-- **`Σ_n c(n, r) e((4n − r²)τ/4) = −e^{πir}η¹⁸ Σ_a e^{πi(2a+1−r)²τ/2}`**. -/
theorem hasSum_phiCoef_line (r : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ phiCoef n r * cexp (2 * π * I * (((4 * n - r ^ 2 : ℤ) : ℂ) * (τ / 4))))
      (-cexp (π * I * r) * (η τ ^ 18 * lineTheta r τ)) := by
  have hP := hasSum_etaProd (norm_cexp_two_pi_I_lt_one hτ)
  have hT : HasSum (fun a : ℤ ↦ cexp (π * I * ((((2 * a + 1 - r : ℤ)) : ℂ) ^ 2 / 2) * τ))
      (lineTheta r τ) := (summable_lineTerm r hτ).hasSum
  have hPn : Summable fun j : ℕ ↦ ‖etaCoef j * cexp (2 * π * I * τ) ^ j‖ :=
    summable_norm_iff.mpr hP.summable
  have hTn := summable_norm_iff.mpr hT.summable
  have hPT := summable_mul_of_summable_norm hPn hTn
  have hm := HasSum.mul hP hT hPT
  have h := hm.mul_left (-cexp (π * I * r) * cexp (3 * π * I * τ / 2))
  have hval : -cexp (π * I * r) * cexp (3 * π * I * τ / 2) *
      (etaProd (cexp (2 * π * I * τ)) * lineTheta r τ) =
      -cexp (π * I * r) * (η τ ^ 18 * lineTheta r τ) := by
    rw [eta_pow_eq hτ]
    ring
  rw [hval] at h
  set g : ℕ × ℤ → ℤ := fun y ↦ (phiIdx (lineIdx r y)).1 with hg
  have hF : HasSum (fun y : ℕ × ℤ ↦ phiKappa (lineIdx r y) *
      cexp (2 * π * I * (((4 * g y - r ^ 2 : ℤ) : ℂ) * (τ / 4))))
      (-cexp (π * I * r) * (η τ ^ 18 * lineTheta r τ)) := by
    convert h using 1
    funext y
    obtain ⟨j, a⟩ := y
    have hd : 4 * g (j, a) - r ^ 2 = 4 * (j : ℤ) + 3 + (2 * a + 1 - r) ^ 2 := by
      have h0 := disc_phiIdx (lineIdx r (j, a))
      rw [phiIdx_lineIdx] at h0
      rw [hg]
      simp only
      rw [h0]
      simp only [lineIdx]
      ring
    rw [hd]
    simp only [phiKappa, lineIdx]
    rw [← Complex.exp_natCast_mul]
    have k1 : cexp (π * I * ((a : ℂ) + ((r - 1 - a : ℤ) : ℂ) + 1)) = cexp (π * I * r) := by
      congr 1
      push_cast
      ring
    have k2 : cexp (2 * π * I * ((((4 * (j : ℤ) + 3 + (2 * a + 1 - r) ^ 2 : ℤ)) : ℂ) * (τ / 4))) =
        cexp (3 * π * I * τ / 2) * cexp ((j : ℂ) * (2 * π * I * τ)) *
          cexp (π * I * ((((2 * a + 1 - r : ℤ)) : ℂ) ^ 2 / 2) * τ) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [k1, k2]
    ring
  have h2 := ((Equiv.sigmaFiberEquiv g).hasSum_iff).mpr hF
  refine h2.sigma fun n ↦ ?_
  have hs : Summable fun c : {y : ℕ × ℤ // g y = n} ↦ phiKappa (lineIdx r c.1) *
      cexp (2 * π * I * (((4 * g c.1 - r ^ 2 : ℤ) : ℂ) * (τ / 4))) :=
    hF.summable.subtype (fun y ↦ g y = n)
  have hE : ∀ c : {y : ℕ × ℤ // g y = n}, phiKappa (lineIdx r c.1) *
      cexp (2 * π * I * (((4 * g c.1 - r ^ 2 : ℤ) : ℂ) * (τ / 4))) =
        phiKappa (lineIdx r c.1) * cexp (2 * π * I * (((4 * n - r ^ 2 : ℤ) : ℂ) * (τ / 4))) := by
    intro c
    rw [c.2]
  simp only [hE] at hs
  have h3 := hs.hasSum
  rw [tsum_mul_right] at h3
  convert h3 using 1
  · funext c
    exact hE c
  · rw [phiCoef_eq_line]

/-- The theta component `h_μ` as the line sum at `r = μ`. -/
theorem hasSum_compTen (μ : ZMod (2 * 1)) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ phiCoef n (μ.val : ℤ) *
      cexp (2 * π * I * (((4 * n - (μ.val : ℤ) ^ 2 : ℤ) : ℂ) * (τ / 4)))) (compTen.comp μ τ) := by
  have h := compTen.hasSum_comp μ hτ
  convert h using 1
  funext n
  have e : 4 * ((1 : ℕ) : ℤ) * n - (μ.val : ℤ) ^ 2 = 4 * n - (μ.val : ℤ) ^ 2 := by push_cast; ring
  have hcond : (4 * n - (μ.val : ℤ) ^ 2 + (μ.val : ℤ) ^ 2) % (4 * ((1 : ℕ) : ℤ)) = 0 := by
    push_cast
    omega
  have hτ4 : τ / (4 * ((1 : ℕ) : ℂ)) = τ / 4 := by norm_num
  rw [e, b_compTen_disc, ← jc_phiC0, jc]
  simp only [hcond, ↓reduceIte, hτ4]

/-- **`h_μ = −e^{πiμ}η¹⁸θ_{1,μ+1}`** on the line. -/
theorem compTen_eq_line (μ : ZMod (2 * 1)) {τ : ℂ} (hτ : 0 < τ.im) :
    compTen.comp μ τ = -cexp (π * I * (μ.val : ℤ)) * (η τ ^ 18 * lineTheta μ.val τ) :=
  (hasSum_compTen μ hτ).unique (hasSum_phiCoef_line μ.val hτ)

/-! ## The semion thetas -/

/-- **`h₁ = η¹⁸θ_{1,0}`**: the `D ≡ 3 (4)` component of `φ_{10,1}`. -/
theorem compTen_one {τ : ℂ} (hτ : 0 < τ.im) : compTen.comp 1 τ = η τ ^ 18 * cosetTheta 0 τ := by
  have hv : ((1 : ZMod (2 * 1)).val : ℤ) = 1 := rfl
  have hc : cosetTheta 0 τ = lineTheta 1 τ := cosetTheta_eq_lineTheta 1 τ
  rw [compTen_eq_line 1 hτ, hv, hc, Int.cast_one, mul_one, Complex.exp_pi_mul_I]
  ring

/-- **`h₀ = −η¹⁸θ_{1,1}`**: the `D ≡ 0 (4)` component of `φ_{10,1}`. -/
theorem compTen_zero {τ : ℂ} (hτ : 0 < τ.im) :
    compTen.comp 0 τ = -(η τ ^ 18 * cosetTheta 1 τ) := by
  have hv : ((0 : ZMod (2 * 1)).val : ℤ) = 0 := rfl
  have hc : cosetTheta 1 τ = lineTheta 0 τ := cosetTheta_eq_lineTheta 0 τ
  rw [compTen_eq_line 0 hτ, hv, hc, Int.cast_zero, mul_zero, Complex.exp_zero]
  ring

/-! ## `ϑ₉(η¹⁸) = 0` and the semion equation -/

/-- **`η′ = (πi/12)E₂η`** (Mathlib's `logDeriv_eta_eq_E2`). -/
theorem hasDerivAt_eta {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt η (π * I / 12 * E2c τ * η τ) τ := by
  have hd : DifferentiableAt ℂ η τ := differentiableAt_eta_of_mem_upperHalfPlaneSet hτ
  have hl := logDeriv_eta_eq_E2 ⟨τ, hτ⟩
  have hne : η τ ≠ 0 := eta_ne_zero hτ
  have hE : E2c τ = EisensteinSeries.E2 ⟨τ, hτ⟩ := by
    unfold E2c
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hτ]
  have h1 : deriv η τ = π * I / 12 * E2c τ * η τ := by
    rw [hE]
    rw [logDeriv_apply] at hl
    change deriv η τ / η τ = _ at hl
    field_simp at hl ⊢
    linear_combination hl
  rw [← h1]
  exact hd.hasDerivAt

/-- **`ϑ_{w+k/2}(ηᵏf) = ηᵏϑ_w f`**: `ηᵏ` is a Serre-flat factor of weight `k/2`. -/
theorem serreC_eta_pow_mul (k : ℕ) (w : ℂ) {f : ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im)
    (hf : DifferentiableAt ℂ f τ) :
    serreC (w + k / 2) (fun σ ↦ η σ ^ k * f σ) τ = η τ ^ k * serreC w f τ := by
  have h1 : HasDerivAt (fun σ ↦ η σ ^ k * f σ)
      ((k : ℂ) * η τ ^ (k - 1) * (π * I / 12 * E2c τ * η τ) * f τ + η τ ^ k * deriv f τ) τ :=
    ((hasDerivAt_eta hτ).pow k).mul hf.hasDerivAt
  have hk : (k : ℂ) * η τ ^ (k - 1) * η τ = k * η τ ^ k := by
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ]
  have hc : (2 * π * I)⁻¹ * (π * I / 12) = 1 / 24 := by
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    ring
  rw [serreC, serreC, h1.deriv]
  linear_combination (k * η τ ^ k * E2c τ * f τ) * hc + (π * I / 12 * E2c τ * f τ *
    (2 * π * I)⁻¹) * hk

theorem differentiableAt_eta_pow (k : ℕ) {σ : ℂ} (hσ : 0 < σ.im) :
    DifferentiableAt ℂ (fun t ↦ η t ^ k) σ :=
  (differentiableAt_eta_of_mem_upperHalfPlaneSet hσ).pow k

/-- A Serre derivative of a function holomorphic on the upper half plane is holomorphic there. -/
theorem differentiableAt_serreC (w : ℂ) {f : ℂ → ℂ}
    (hf : ∀ σ : ℂ, 0 < σ.im → DifferentiableAt ℂ f σ) {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ (serreC w f) τ := by
  have hU : IsOpen {t : ℂ | 0 < t.im} := isOpen_lt continuous_const Complex.continuous_im
  have hfd : DifferentiableOn ℂ f {t : ℂ | 0 < t.im} :=
    fun t ht ↦ (hf t ht).differentiableWithinAt
  have hD : DifferentiableAt ℂ (deriv f) τ :=
    ((hfd.deriv hU) τ hτ).differentiableAt (hU.mem_nhds hτ)
  have hE2 : DifferentiableAt ℂ E2c τ :=
    (UpperHalfPlane.mdifferentiableAt_iff (τ := ⟨τ, hτ⟩)).mp (E2_mdifferentiable ⟨τ, hτ⟩)
  unfold serreC
  exact (hD.const_mul _).sub ((hE2.const_mul _).mul (hf τ hτ))

/-- Each coset theta is `±h_μ/η¹⁸` for a theta component `h_μ` of `φ_{10,1}`. -/
theorem exists_compTen_eq (c : ZMod 2) : ∃ μ : ZMod (2 * 1), ∃ s : ℂ, s ≠ 0 ∧
    ∀ σ : ℂ, 0 < σ.im → compTen.comp μ σ = s * (η σ ^ 18 * cosetTheta c σ) := by
  fin_cases c
  · exact ⟨1, 1, one_ne_zero, fun σ hσ ↦ by rw [compTen_one hσ, one_mul]; rfl⟩
  · exact ⟨0, -1, by norm_num, fun σ hσ ↦ by rw [compTen_zero hσ]; ring_nf; rfl⟩

theorem differentiableAt_cosetTheta (c : ZMod 2) {σ : ℂ} (hσ : 0 < σ.im) :
    DifferentiableAt ℂ (cosetTheta c) σ := by
  obtain ⟨μ, s, hs, h⟩ := exists_compTen_eq c
  have hU : IsOpen {t : ℂ | 0 < t.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd : DifferentiableAt ℂ (fun t ↦ s⁻¹ * (compTen.comp μ t / η t ^ 18)) σ :=
    ((compTen.differentiableAt_comp μ hσ).div (differentiableAt_eta_pow 18 hσ)
      (pow_ne_zero _ (eta_ne_zero hσ))).const_mul _
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hσ] with t ht
  rw [h t ht]
  have hne : η t ≠ 0 := eta_ne_zero ht
  field_simp

/-- **The semion equation**: `ϑ_{5/2}ϑ_{1/2}θ_{1,μ} = (5/576)E₄θ_{1,μ}` for both coset thetas of
`√2ℤ`. -/
theorem serreC_serreC_cosetTheta (c : ZMod 2) {τ : ℂ} (hτ : 0 < τ.im) :
    serreC (5 / 2) (serreC (1 / 2) (cosetTheta c)) τ = 5 / 576 * e4C τ * cosetTheta c τ := by
  obtain ⟨μ, s, hs, h⟩ := exists_compTen_eq c
  have step1 : ∀ σ : ℂ, 0 < σ.im →
      serreC (19 / 2) (compTen.comp μ) σ = s * (η σ ^ 18 * serreC (1 / 2) (cosetTheta c) σ) := by
    intro σ hσ
    rw [serreC_congr_smul (19 / 2) s h hσ, show (19 / 2 : ℂ) = 1 / 2 + ((18 : ℕ) : ℂ) / 2 by
      norm_num, serreC_eta_pow_mul 18 _ hσ (differentiableAt_cosetTheta c hσ)]
  have hd2 : DifferentiableAt ℂ (serreC (1 / 2) (cosetTheta c)) τ :=
    differentiableAt_serreC _ (fun σ hσ ↦ differentiableAt_cosetTheta c hσ) hτ
  have step2 : serreC (23 / 2) (serreC (19 / 2) (compTen.comp μ)) τ =
      s * (η τ ^ 18 * serreC (5 / 2) (serreC (1 / 2) (cosetTheta c)) τ) := by
    rw [serreC_congr_smul (23 / 2) s step1 hτ, show (23 / 2 : ℂ) = 5 / 2 + ((18 : ℕ) : ℂ) / 2 by
      norm_num, serreC_eta_pow_mul 18 _ hτ hd2]
  have key := serreC_serreC_compTen μ hτ
  rw [step2, h τ hτ] at key
  have hne : s * η τ ^ 18 ≠ 0 := mul_ne_zero hs (pow_ne_zero _ (eta_ne_zero hτ))
  apply mul_left_cancel₀ hne
  linear_combination key

/-! ## The semion characters `θ_{1,μ}/η` -/

/-- The characters `χ_μ = θ_{1,μ}/η` of `SU(2)₁` (the semion). -/
noncomputable def semionChar (c : ZMod 2) (τ : ℂ) : ℂ := cosetTheta c τ / η τ

theorem differentiableAt_semionChar (c : ZMod 2) {σ : ℂ} (hσ : 0 < σ.im) :
    DifferentiableAt ℂ (semionChar c) σ :=
  (differentiableAt_cosetTheta c hσ).div (differentiableAt_eta_of_mem_upperHalfPlaneSet hσ)
    (eta_ne_zero hσ)

/-- **The Mathur–Mukhi–Sen equation of the semion**: `ϑ₂ϑ₀χ_μ = (5/576)E₄χ_μ`, that is
`(D² − (1/6)E₂D − (5/576)E₄)χ_μ = 0` with `D = q d/dq`. -/
theorem serreC_serreC_semionChar (c : ZMod 2) {τ : ℂ} (hτ : 0 < τ.im) :
    serreC 2 (serreC 0 (semionChar c)) τ = 5 / 576 * e4C τ * semionChar c τ := by
  have hθ : ∀ σ : ℂ, 0 < σ.im → cosetTheta c σ = 1 * (η σ ^ 1 * semionChar c σ) := by
    intro σ hσ
    have hne : η σ ≠ 0 := eta_ne_zero hσ
    rw [semionChar]
    field_simp
  have step1 : ∀ σ : ℂ, 0 < σ.im →
      serreC (1 / 2) (cosetTheta c) σ = 1 * (η σ ^ 1 * serreC 0 (semionChar c) σ) := by
    intro σ hσ
    rw [serreC_congr_smul (1 / 2) 1 hθ hσ, show (1 / 2 : ℂ) = 0 + ((1 : ℕ) : ℂ) / 2 by norm_num,
      serreC_eta_pow_mul 1 0 hσ (differentiableAt_semionChar c hσ)]
  have hd : DifferentiableAt ℂ (serreC 0 (semionChar c)) τ :=
    differentiableAt_serreC _ (fun σ hσ ↦ differentiableAt_semionChar c hσ) hτ
  have key := serreC_serreC_cosetTheta c hτ
  rw [serreC_congr_smul (5 / 2) 1 step1 hτ, show (5 / 2 : ℂ) = 2 + ((1 : ℕ) : ℂ) / 2 by norm_num,
    serreC_eta_pow_mul 1 2 hτ hd, hθ τ hτ] at key
  have hne : η τ ≠ 0 := eta_ne_zero hτ
  apply mul_left_cancel₀ hne
  linear_combination key

/-- The indicial equation `x² − x/6 − 5/576 = 0` of `ϑ₂ϑ₀χ = (5/576)E₄χ` has the roots `−1/24`
and `5/24`, the leading exponents of `χ₀ = q^{−1/24}(1 + ⋯)` and `χ₁ = 2q^{5/24}(1 + ⋯)`:
`x = h − c/24` with `c = 1`, `h ∈ {0, 1/4}`. -/
theorem indicial_semion (x : ℚ) : x ^ 2 - x / 6 - 5 / 576 = 0 ↔ x = -1 / 24 ∨ x = 5 / 24 := by
  constructor
  · intro h
    have h' : (x + 1 / 24) * (x - 5 / 24) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h1 | h1
    · left
      linarith
    · right
      linarith
  · rintro (rfl | rfl) <;> norm_num

end TauTrack.Braiding.SemionTheta
