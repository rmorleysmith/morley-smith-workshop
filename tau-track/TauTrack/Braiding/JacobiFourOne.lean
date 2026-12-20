module

public import TauTrack.Braiding.LatticeJacobi
public import TauTrack.Siegel.JacobiDimBound
public import TauTrack.Siegel.ThetaJacobi
public import TauTrack.Braiding.JacobiMul

/-!
# `J_{4,1}` is the line of the `E₈` root theta function (S76)

`LatticeJacobi.lean` made the restriction `φ_α(τ, w) = θ_{E₈}(τ, wα)` of the `E₈` theta function to
the line through a root `α` into a corpus `Siegel.JacobiForm 4 1` (`e8LineJacobi`). Here:

* `lineCoef_e8_zero_zero`: its constant coefficient is `1` (only `u = 0` has norm `0`).
* **`jacobiFourOne_coef`, `jacobiFourOne_eq`**: every Jacobi form `φ` of weight `4` and index `1`
  with coefficients `c(n, r)` has `c(n, r) = c(0, 0)·#{u ∈ E₈ : ‖u‖² = 2n, ⟪u, α⟫ = r}` and
  `φ = c(0, 0)·φ_α`. So `J_{4,1}` is one-dimensional, spanned by `φ_α`: this is `E_{4,1}`.
  Proof: `φ − c(0, 0)φ_α` has coefficients `d(4n − r²)` vanishing at `4n − r² ≤ 0`, i.e. it is a
  Jacobi cusp form, and the corpus's Taylor argument (`Siegel.jacobi_one_eq_zero_of_low`,
  `J^cusp_{k,1} ↪ S_k ⊕ S_{k+2}`) kills it since `S₄ = S₆ = 0`.
* **`e8Line_root_eq`, `lineCoef_root_eq`**: the `240` root lines are one function, and the counts
  `#{u ∈ E₈ : ‖u‖² = 2n, ⟪u, α⟫ = r}` do not depend on the root `α`. Classically this follows from
  the transitivity of the Weyl group on the roots; here it comes from `dim J_{4,1} = 1`.
* **`fjCoeff_two_thetaE8`**: the first Fourier–Jacobi coefficient of the degree-two theta series
  of `E₈` is `240·φ_α`: `Θ⁽²⁾_{E₈}(τ, z, τ′) = E₄(τ) + 240·E_{4,1}(τ, z)e^{2πiτ′} + ⋯`
  (the corpus's `Siegel.fjCoeff_thetaModularForm` sums `φ_v` over the `240` roots `v`).
* `jacobiOne_eq_zero_of_odd`: `J_{k,1} = 0` for odd `k`. The law for `−1 ∈ SL₂(ℤ)` makes `φ` odd
  in `z`, while index-one coefficients depend only on `4n − r²`, so `φ` is even in `z`.
* `fjCoeff_zero_thetaE8`: the zeroth Fourier–Jacobi coefficient of `Θ⁽²⁾_{E₈}` is `E₄`.
* **`finrank_jacobiOneCoeffs`**: on coefficient functions (`jacobiOneCoeffs k`, the full space,
  next to the corpus's cusp space `jacobiCuspCoeffs k`),
  `dim J_{k,1} = dim M_k + dim S_{k+2}` for even `k ≥ 4`, `k ≠ 6`. The constant term splits off
  (`sub_smul_mem_jacobiCuspCoeffs`, `splitEquiv`: `J_{k,1} ≅ ℂ × J^cusp_{k,1}`) once there is an
  element with `c(0, 0) = 1`; that element is `E₄ᵃE₆ᵇ·E_{4,1}` (`JacobiMul.mulForm`). Weight `6`
  needs `E_{6,1}`, which is not constructed.

Classical: Eichler–Zagier, *The theory of Jacobi forms* (1985), Theorem 3.5 and §2 (`E_{4,1}`,
`dim J_{4,1} = 1`, `J_{k,1} = 0` for odd `k`) and §7 (the Fourier–Jacobi coefficients of
`Θ⁽²⁾_{E₈} = E⁽²⁾₄`, Witt 1941) `[memory]`. No novelty is claimed.
-/

@[expose] public section

open Complex Module ZLattice
open scoped Real RealInnerProductSpace

namespace TauTrack.Braiding.JacobiFourOne

open LatticeJacobi Siegel

/-! ## The constant coefficient of the root line -/

/-- **The constant coefficient of `φ_α` is `1`**: only `u = 0` has `‖u‖² = 0`. -/
theorem lineCoef_e8_zero_zero {α : E8Space} (hα : α ∈ e8) : lineCoef e8 α 0 0 = 1 := by
  rw [lineCoef, Nat.card_eq_one_iff_exists]
  refine ⟨⟨0, by simp [lineIndex]⟩, ?_⟩
  rintro ⟨u, hu⟩
  have h := (lineIndex_spec isEven_e8 hα u).1
  rw [show lineIndex e8 α u = (0, 0) from hu] at h
  have hu0 : (u : E8Space) = 0 :=
    norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (by simpa using h))
  exact Subtype.ext (Subtype.ext hu0)

/-- The `(n, r)` expansion of the root line, as a function of `(τ, w)`. -/
theorem hasSum_e8Line {α : E8Space} (hα : α ∈ e8) {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ (lineCoef e8 α nr.1 nr.2 : ℂ) *
      cexp (2 * π * I * (nr.1 * τ + nr.2 * w))) (e8Line α τ w) := by
  rw [e8Line_eq_jacobiThetaL α hτ]
  exact hasSum_jacobiThetaL_line isEven_e8 hα hτ w

/-! ## `J_{4,1} = ℂ φ_α` -/

/-- **Every Jacobi form of weight 4 and index 1 has the coefficients of the `E₈` root line**, up
to the constant `c(0, 0)`: `c(n, r) = c(0, 0)·#{u ∈ E₈ : ‖u‖² = 2n, ⟪u, α⟫ = r}`. -/
theorem jacobiFourOne_coef (φ : JacobiForm 4 1) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    {α : E8Space} (hα : α ∈ e8) (h2 : ‖α‖ ^ 2 = 2) (n r : ℤ) :
    c n r = c 0 0 * lineCoef e8 α n r := by
  obtain ⟨c', hs', hc'⟩ := φ.expansion
  have hcc' : ∀ n r, c n r = c' n r := coef_eq_of_hasSum_two hc hc'
  have hsc : ∀ n r, c n r ≠ 0 → r ^ 2 ≤ 4 * n * 1 := fun n r h ↦ hs' n r (by rwa [← hcc'])
  have hm : ‖α‖ ^ 2 = 2 * (1 : ℤ) := by rw [h2]; norm_num
  set Φ := e8LineJacobi hα hm
  set a : ℤ → ℤ → ℂ := fun n r ↦ (lineCoef e8 α n r : ℂ) with ha
  have hE : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ a nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (Φ.toFun τ z) := fun τ hτ z ↦ hasSum_e8Line hα hτ z
  have hsa : ∀ n r, a n r ≠ 0 → r ^ 2 ≤ 4 * n * 1 := fun n r h ↦
    sq_le_of_lineCoef_ne_zero isEven_e8 hα hm (n := n) (r := r) (by simpa [ha] using h)
  set D : ℤ → ℂ := indexOneC c - c 0 0 • indexOneC a with hD
  have hjD : ∀ n r, jc D n r = c n r - c 0 0 * a n r := by
    intro n r
    have h1 := jc_indexOneC φ hc n r
    have h2 := jc_indexOneC Φ hE n r
    simp only [jc] at h1 h2
    simp only [jc, hD, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, h2]
  have hexp : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc D nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        ((fun τ z ↦ φ.toFun τ z - c 0 0 * Φ.toFun τ z) τ z) := by
    intro τ hτ z
    have h := (hc τ hτ z).sub ((hE τ hτ z).mul_left (c 0 0))
    convert h using 1
    funext nr
    rw [hjD]
    ring
  have hS : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      (fun τ z ↦ φ.toFun τ z - c 0 0 * Φ.toFun τ z) (-1 / τ) (z / τ) =
        τ ^ ((4 : ℕ) : ℤ) * cexp (2 * π * I * (z ^ 2 / τ)) *
          (fun τ z ↦ φ.toFun τ z - c 0 0 * Φ.toFun τ z) τ z := by
    intro τ hτ z
    simp only
    rw [JacobiForm.S_law φ hτ z, JacobiForm.S_law Φ hτ z]
    push_cast
    ring
  have ha00 : a 0 0 = 1 := by simp [ha, lineCoef_e8_zero_zero hα]
  have hneg : ∀ N ≤ 0, D N = 0 := by
    intro N hN
    rcases hN.lt_or_eq with hN | rfl
    · simp [hD, JacobiMul.indexOneC_neg hsc hN, JacobiMul.indexOneC_neg hsa hN]
    · simp [hD, indexOneC, ha00]
  have h4 : levelOneDimS 4 = 0 := rfl
  have h6 : levelOneDimS (4 + 2) = 0 := rfl
  have h03 := jacobi_one_eq_zero_of_low 4 hexp hS hneg
    (fun n hn ↦ jAcoef_nonpos hneg n (by rw [h4] at hn; simpa using hn))
    (fun n hn ↦ jBcoef_nonpos hneg n (by rw [h6] at hn; simpa using hn))
  have hN := h03 (4 * n - r ^ 2) (by rcases sq_mod_four r with h | h <;> omega)
  have := hjD n r
  simp only [jc] at this
  rw [hN] at this
  exact (sub_eq_zero.mp this.symm)

/-- **`J_{4,1} = ℂ·E_{4,1}`**: every Jacobi form of weight 4 and index 1 is `c(0, 0)` times the
`E₈` root line `φ_α(τ, z) = θ_{E₈}(τ, zα)`. -/
theorem jacobiFourOne_eq (φ : JacobiForm 4 1) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    {α : E8Space} (hα : α ∈ e8) (h2 : ‖α‖ ^ 2 = 2) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    φ.toFun τ z = c 0 0 * e8Line α τ z := by
  refine (hc τ hτ z).unique ?_
  have h := (hasSum_e8Line hα hτ z).mul_left (c 0 0)
  convert h using 1
  funext nr
  rw [jacobiFourOne_coef φ hc hα h2]
  ring

/-- **`dim J_{4,1} = 1`**, in the form: every `φ ∈ J_{4,1}` is a multiple of `φ_α`. -/
theorem exists_eq_smul_e8Line (φ : JacobiForm 4 1) {α : E8Space} (hα : α ∈ e8)
    (h2 : ‖α‖ ^ 2 = 2) : ∃ c : ℂ, ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ, φ.toFun τ z = c * e8Line α τ z := by
  obtain ⟨c, -, hc⟩ := φ.expansion
  exact ⟨c 0 0, fun τ hτ z ↦ jacobiFourOne_eq φ hc hα h2 hτ z⟩

/-! ## The 240 root lines -/

/-- **The 240 root lines are one function**: `θ_{E₈}(τ, wα) = θ_{E₈}(τ, wβ)` for roots `α, β`. -/
theorem e8Line_root_eq {α β : E8Space} (hα : α ∈ e8) (hβ : β ∈ e8) (h2α : ‖α‖ ^ 2 = 2)
    (h2β : ‖β‖ ^ 2 = 2) {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) : e8Line β τ w = e8Line α τ w := by
  have h := jacobiFourOne_eq (e8LineJacobi hβ (m := 1) (by rw [h2β]; norm_num))
    (c := fun n r ↦ (lineCoef e8 β n r : ℂ)) (fun τ hτ z ↦ hasSum_e8Line hβ hτ z) hα h2α hτ w
  rw [lineCoef_e8_zero_zero hβ, Nat.cast_one, one_mul] at h
  exact h

/-- **The counts do not depend on the root**: for roots `α, β` of `E₈`,
`#{u : ‖u‖² = 2n, ⟪u, β⟫ = r} = #{u : ‖u‖² = 2n, ⟪u, α⟫ = r}`. -/
theorem lineCoef_root_eq {α β : E8Space} (hα : α ∈ e8) (hβ : β ∈ e8) (h2α : ‖α‖ ^ 2 = 2)
    (h2β : ‖β‖ ^ 2 = 2) (n r : ℤ) : lineCoef e8 β n r = lineCoef e8 α n r := by
  have h := jacobiFourOne_coef (e8LineJacobi hβ (m := 1) (by rw [h2β]; norm_num))
    (c := fun n r ↦ (lineCoef e8 β n r : ℂ)) (fun τ hτ z ↦ hasSum_e8Line hβ hτ z) hα h2α n r
  rw [lineCoef_e8_zero_zero hβ, Nat.cast_one, one_mul] at h
  exact_mod_cast h

/-! ## The first Fourier–Jacobi coefficient of `Θ⁽²⁾_{E₈}` -/

theorem finrank_e8Space_eq : finrank ℝ E8Space = 2 * 4 := finrank_e8Space

/-- **`E₈` has `240` roots**, counted as the subtype used by
`Siegel.fjCoeff_thetaModularForm`. -/
theorem card_roots_e8 :
    Nat.card {v : e8 // ‖(v : E8Space)‖ ^ 2 = ((2 : ℤ) : ℝ)} = 240 := by
  have h := isEven_e8.representationNumber_two_mul_of_finrank_eq_eight isUnimodular_e8
    finrank_e8Space (m := 1) one_ne_zero
  rw [representationNumber_def] at h
  rw [← Nat.card_coe_set_eq] at h
  have e : {v : e8 // ‖(v : E8Space)‖ ^ 2 = ((2 : ℤ) : ℝ)} ≃ shell e8 (2 * ((1 : ℕ) : ℝ)) :=
    { toFun := fun v ↦ ⟨v.1, mem_shell.mpr ⟨v.1.2, by simpa using v.2⟩⟩
      invFun := fun v ↦ ⟨⟨v.1, (mem_shell.mp v.2).1⟩, by simpa using (mem_shell.mp v.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, h]
  simp

/-- **The first Fourier–Jacobi coefficient of the degree-two theta series of `E₈` is
`240·E_{4,1}`**:
`φ₁(τ, z) = ∑_{v root} θ_{E₈}(τ, zv) = 240·θ_{E₈}(τ, zα)` for any root `α`. (In the corpus's
indexing the coefficient of `e^{πicτ′}` is `fjCoeff _ c`, so index `1` is `c = 2`.) -/
theorem fjCoeff_two_thetaE8 {α : E8Space} (hα : α ∈ e8) (h2 : ‖α‖ ^ 2 = 2) {τ : ℂ}
    (hτ : 0 < τ.im) (z : ℂ) :
    fjCoeff (thetaModularForm (n := Fin 2) isEven_e8 isUnimodular_e8 finrank_e8Space_eq) 2 τ z =
      240 * e8Line α τ z := by
  rw [fjCoeff_thetaModularForm isEven_e8 isUnimodular_e8 finrank_e8Space_eq 2 hτ z]
  have hterm (v : {v : e8 // ‖(v : E8Space)‖ ^ 2 = ((2 : ℤ) : ℝ)}) :
      jacobiThetaL e8 τ z ((v : e8) : E8Space) = e8Line α τ z := by
    rw [← e8Line_eq_jacobiThetaL _ hτ]
    exact e8Line_root_eq hα (v : e8).2 h2 (by simpa using v.2) hτ z
  rw [tsum_congr hterm, tsum_const, card_roots_e8, nsmul_eq_mul]
  norm_num

/-- **The zeroth Fourier–Jacobi coefficient of `Θ⁽²⁾_{E₈}` is `E₄`**: only `v = 0` has norm `0`,
and `θ_{E₈}(τ, 0) = E₄(τ)`. With `fjCoeff_two_thetaE8`,
`Θ⁽²⁾_{E₈} = E₄(τ) + 240·E_{4,1}(τ, z)e^{2πiτ′} + ⋯`. -/
theorem fjCoeff_zero_thetaE8 {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    fjCoeff (thetaModularForm (n := Fin 2) isEven_e8 isUnimodular_e8 finrank_e8Space_eq) 0 τ z =
      ModularForm.E₄ ⟨τ, hτ⟩ := by
  rw [fjCoeff_thetaModularForm isEven_e8 isUnimodular_e8 finrank_e8Space_eq 0 hτ z]
  have hu : ∀ v : {v : e8 // ‖(v : E8Space)‖ ^ 2 = ((0 : ℤ) : ℝ)}, v = ⟨0, by simp⟩ := by
    rintro ⟨v, hv⟩
    refine Subtype.ext (Subtype.ext ?_)
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (by simpa using hv))
  rw [(hasSum_single (⟨0, by simp⟩ : {v : e8 // ‖(v : E8Space)‖ ^ 2 = ((0 : ℤ) : ℝ)})
    fun b hb ↦ (hb (hu b)).elim).tsum_eq, ZeroMemClass.coe_zero,
    ← e8Line_eq_jacobiThetaL _ hτ, e8Line_of_im_pos _ hτ,
    show csmul z ((0 : E8Space), (0 : E8Space)) = 0 by simp [csmul], e8Theta_zero]

/-! ## Odd weight -/

/-- **`J_{k,1} = 0` for odd `k`.** The law for `−1 ∈ SL₂(ℤ)` gives `φ(τ, −z) = (−1)ᵏ φ(τ, z)`,
while `c(n, −r) = c(n, r)` since index-one coefficients depend only on `4n − r²`. -/
theorem jacobiOne_eq_zero_of_odd {k : ℤ} (hk : Odd k) (φ : JacobiForm k 1) {τ : ℂ}
    (hτ : 0 < τ.im) (z : ℂ) : φ.toFun τ z = 0 := by
  obtain ⟨c, -, hc⟩ := φ.expansion
  have hsym : ∀ n r, c n (-r) = c n r := fun n r ↦ by
    rw [← jc_indexOneC φ hc n (-r), ← jc_indexOneC φ hc n r]
    simp [jc]
  have hmin : φ.toFun τ (-z) = -φ.toFun τ z := by
    have h := φ.modular (-1) 0 0 (-1) (by norm_num) τ hτ z
    have e1 : ((-1 : ℤ) * τ + (0 : ℤ)) / ((0 : ℤ) * τ + (-1 : ℤ)) = τ := by push_cast; ring
    have e2 : z / ((0 : ℤ) * τ + (-1 : ℤ)) = -z := by push_cast; ring
    rw [e1, e2] at h
    rw [h]
    push_cast
    simp only [zero_mul, zero_div, mul_zero, Complex.exp_zero, mul_one, zero_add]
    rw [hk.neg_one_zpow, neg_one_mul]
  have hplus : φ.toFun τ (-z) = φ.toFun τ z := by
    let σ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)
    have h := hc τ hτ (-z)
    rw [← σ.hasSum_iff] at h
    refine h.unique ?_
    convert hc τ hτ z using 1
    funext nr
    simp only [Function.comp_apply, σ, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
      id_eq, Equiv.neg_apply, hsym]
    congr 2
    push_cast
    ring
  have : 2 * φ.toFun τ z = 0 := by
    rw [two_mul]
    nth_rewrite 1 [← hplus]
    rw [hmin, neg_add_cancel]
  simpa using this

/-! ## The full space `J_{k,1}` -/

/-- **The coefficient functions of all Jacobi forms of weight `k` and index 1**, cusp forms or
not: as `Siegel.jacobiCuspCoeffs`, but required to vanish only at `N < 0`. Every
`φ ∈ J_{k,1}` gives one (`indexOneC_mem_jacobiOneCoeffs`). -/
def jacobiOneCoeffs (k : ℤ) : Submodule ℂ (ℤ → ℂ) where
  carrier := {d | (∀ N < 0, d N = 0) ∧ DiscSupported d ∧ ∃ f : ℂ → ℂ → ℂ,
    (∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (f τ z)) ∧
    (∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      f (-1 / τ) (z / τ) = τ ^ k * cexp (2 * π * I * (z ^ 2 / τ)) * f τ z)}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, 0, fun _ _ _ ↦ by simp [jc, hasSum_zero],
    fun _ _ _ ↦ by simp⟩
  add_mem' := by
    rintro d e ⟨hd0, hd4, f, hf, hfS⟩ ⟨he0, he4, g, hg, hgS⟩
    refine ⟨fun N hN ↦ by simp [hd0 N hN, he0 N hN], fun N hN ↦ by simp [hd4 N hN, he4 N hN],
      fun τ z ↦ f τ z + g τ z, fun τ hτ z ↦ ?_, fun τ hτ z ↦ ?_⟩
    · convert (hf τ hτ z).add (hg τ hτ z) using 1
      funext nr; simp [jc, add_mul]
    · beta_reduce; rw [hfS τ hτ z, hgS τ hτ z]; ring
  smul_mem' := by
    rintro c d ⟨hd0, hd4, f, hf, hfS⟩
    refine ⟨fun N hN ↦ by simp [hd0 N hN], fun N hN ↦ by simp [hd4 N hN],
      fun τ z ↦ c * f τ z, fun τ hτ z ↦ ?_, fun τ hτ z ↦ ?_⟩
    · convert (hf τ hτ z).mul_left c using 1
      funext nr; simp [jc, mul_assoc]
    · beta_reduce; rw [hfS τ hτ z]; ring

theorem jacobiCuspCoeffs_le_jacobiOneCoeffs (k : ℤ) : jacobiCuspCoeffs k ≤ jacobiOneCoeffs k :=
  fun _ ⟨h0, h4, f, hf, hS⟩ ↦ ⟨fun N hN ↦ h0 N hN.le, h4, f, hf, hS⟩

/-- The discriminant function `c₀ = indexOneC c` of `φ ∈ J_{k,1}` lies in `jacobiOneCoeffs k`. -/
theorem indexOneC_mem_jacobiOneCoeffs {k : ℤ} (φ : JacobiForm k 1) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) :
    indexOneC c ∈ jacobiOneCoeffs k :=
  ⟨fun _ hN ↦ JacobiMul.indexOneC_neg (JacobiMul.JacobiForm.coef_support φ hc) hN,
    JacobiMul.discSupported_indexOneC c, φ.toFun,
    fun τ hτ z ↦ by simpa only [jc_indexOneC φ hc] using hc τ hτ z,
    fun _ hτ z ↦ JacobiForm.S_law φ hτ z⟩

/-- **Splitting off the constant term**: if `e ∈ J_{k,1}` has `e(0) = 1`, then `d − d(0)e` is a
cusp form for every `d ∈ J_{k,1}`. -/
theorem sub_smul_mem_jacobiCuspCoeffs {k : ℤ} {d e : ℤ → ℂ} (hd : d ∈ jacobiOneCoeffs k)
    (he : e ∈ jacobiOneCoeffs k) (he1 : e 0 = 1) : d - d 0 • e ∈ jacobiCuspCoeffs k := by
  obtain ⟨hd0, hd4, f, hf, hfS⟩ := hd
  obtain ⟨he0, he4, g, hg, hgS⟩ := he
  refine ⟨fun N hN ↦ ?_, fun N hN ↦ by simp [hd4 N hN, he4 N hN],
    fun τ z ↦ f τ z - d 0 * g τ z, fun τ hτ z ↦ ?_, fun τ hτ z ↦ ?_⟩
  · rcases hN.lt_or_eq with hN | rfl
    · simp [hd0 N hN, he0 N hN]
    · simp [he1]
  · convert (hf τ hτ z).sub ((hg τ hτ z).mul_left (d 0)) using 1
    funext nr
    simp only [jc, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · beta_reduce
    rw [hfS τ hτ z, hgS τ hτ z]
    ring

/-- `J_{k,1} ≅ ℂ × J^cusp_{k,1}`, `d ↦ (d(0), d − d(0)e)`, given `e ∈ J_{k,1}` with `e(0) = 1`. -/
noncomputable def splitEquiv {k : ℤ} {e : ℤ → ℂ} (he : e ∈ jacobiOneCoeffs k) (he1 : e 0 = 1) :
    jacobiOneCoeffs k ≃ₗ[ℂ] ℂ × jacobiCuspCoeffs k where
  toFun d := ((d : ℤ → ℂ) 0, ⟨d - (d : ℤ → ℂ) 0 • e, sub_smul_mem_jacobiCuspCoeffs d.2 he he1⟩)
  invFun p := ⟨p.1 • e + p.2,
    (jacobiOneCoeffs k).add_mem ((jacobiOneCoeffs k).smul_mem _ he)
      (jacobiCuspCoeffs_le_jacobiOneCoeffs k p.2.2)⟩
  map_add' d d' := by
    refine Prod.ext (by simp) (Subtype.ext ?_)
    funext N
    simp only [Submodule.coe_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Prod.snd_add]
    ring
  map_smul' c d := by
    refine Prod.ext (by simp) (Subtype.ext ?_)
    funext N
    simp only [SetLike.val_smul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, RingHom.id_apply,
      Prod.smul_snd]
    ring
  left_inv d := by
    apply Subtype.ext
    funext N
    simp
  right_inv p := by
    have h0 : (p.2 : ℤ → ℂ) 0 = 0 := p.2.2.1 0 le_rfl
    refine Prod.ext (by simp [he1, h0]) (Subtype.ext ?_)
    funext N
    simp [he1, h0]

/-- **`dim J_{k,1} = dim M_k + dim S_{k+2}`** for even `k ≥ 4`, `k ≠ 6`: the Eisenstein part is
spanned by `gE_{4,1}`, `g = E₄ᵃE₆ᵇ` of weight `k − 4` (`JacobiMul.mulForm`), and the cusp part has
dimension `dim S_k + dim S_{k+2}` (`Siegel.finrank_jacobiCuspCoeffs`). -/
theorem finrank_jacobiOneCoeffs {k : ℕ} (hk : Even k) (h4 : 4 ≤ k) (h6 : k ≠ 6) :
    Module.finrank ℂ (jacobiOneCoeffs k) = levelOneDimM k + levelOneDimS (k + 2) := by
  obtain ⟨α, hα, h2⟩ := exists_root_e8
  have hm : ‖α‖ ^ 2 = 2 * (1 : ℤ) := by rw [h2]; norm_num
  obtain ⟨g, hg0⟩ := JacobiMul.exists_modularForm_coeff_zero_eq_one (w := (k : ℤ) - 4)
    (by omega) (by obtain ⟨t, ht⟩ := hk; exact ⟨(t : ℤ) - 2, by omega⟩) (by omega)
  have hK : ((k : ℕ) : ℤ) = (k : ℤ) - 4 + 4 := by ring
  have he := JacobiMul.hasSum_mulForm g (e8LineJacobi hα hm) one_pos hK
    (c := fun n r ↦ (lineCoef e8 α n r : ℂ)) (fun τ hτ z ↦ hasSum_e8Line hα hτ z)
  have hmem := indexOneC_mem_jacobiOneCoeffs _ he
  have h1 : indexOneC (JacobiMul.mulCoef (fun i ↦ (UpperHalfPlane.qExpansion 1 g).coeff i)
      (fun n r ↦ (lineCoef e8 α n r : ℂ))) 0 = 1 := by
    rw [JacobiMul.indexOneC_zero, JacobiMul.mulForm_coef_zero_zero, hg0,
      lineCoef_e8_zero_zero hα]
    simp
  rw [LinearEquiv.finrank_eq (splitEquiv hmem h1), Module.finrank_prod, Module.finrank_self,
    finrank_jacobiCuspCoeffs hk]
  unfold levelOneDimS levelOneDimM
  split_ifs <;> omega

end TauTrack.Braiding.JacobiFourOne
