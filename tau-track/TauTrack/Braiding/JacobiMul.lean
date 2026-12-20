module

public import TauTrack.Siegel.JacobiDimEq
public import TauTrack.Siegel.JacobiIndexOne
public import TauTrack.S55.EisensteinTable

/-!
# A Jacobi form times a level-one modular form, and the non-cusp part of `J_{k,1}`

For a level-one modular form `g = Σ a(i) qⁱ` of weight `j` and a Jacobi form
`φ = Σ c(n, r) qⁿ ζʳ` of weight `k` and index `m > 0`, the product `g(τ) φ(τ, z)` is a Jacobi form
of weight `j + k` and index `m`, with coefficients `Σ_{0 ≤ i ≤ n} a(i) c(n − i, r)`.

* `modularForm_ofComplex_modular`: `g((pτ + q)/(rτ + s)) = (rτ + s)ʲ g(τ)` for every
  `(p q; r s) ∈ SL₂(ℤ)`, on `ℂ` through `ofComplex` (the `S`-case is
  `Siegel.modularForm_ofComplex_S`).
* `mulCoef a c n r = Σ_{i ∈ range (n.toNat + 1)} a(i) c(n − i, r)`, and **`hasSum_mulCoef`**: the
  Cauchy product of `Σ a(i) qⁱ` and `Σ c(n, r) qⁿζʳ`, for `c` vanishing at `n < 0`.
* **`mulForm g φ hm hK : Siegel.JacobiForm K m`**, `K = j + k`, with
  `(mulForm g φ hm hK).toFun τ z = g(ofComplex τ) φ(τ, z)` (`mulForm_apply`).
* **`hasSum_mulForm`**: if `φ` has coefficients `c`, then `g·φ` has coefficients
  `mulCoef (qExpansion 1 g).coeff c`; `mulForm_coef_zero_zero`: the `(0, 0)` coefficient is
  `a(0) c(0, 0)`.
* **`sub_mem_jacobiCuspCoeffs`**: given `E ∈ J_{4,1}` with `e(0, 0) = 1` and `g ∈ M_{k−4}` with
  constant term `1`, every `φ ∈ J_{k,1}` with coefficients `c` has
  `c₀ − c(0, 0)·c₀^{gE} ∈ jacobiCuspCoeffs k` (in discriminant form, `indexOneC`): `φ − c(0, 0) gE`
  is a cusp form.
* `exists_modularForm_coeff_zero_eq_one`: for even `w ≥ 0`, `w ≠ 2`, the monomial `E₄ᵃE₆ᵇ`
  (`4a + 6b = w`, `S55.mono`) has constant term `1`; **`exists_sub_mem_jacobiCuspCoeffs`** combines
  the two for every even `k ≥ 4`, `k ≠ 6`.

Classical: Eichler–Zagier (1985), §1 (the product of a modular form and a Jacobi form, making
`J_{*,*}` a module over `M_*`) and §3 (the structure of `J_{k,1}`: `E_{4,1}`, `E_{6,1}`, and the
splitting into an Eisenstein part and cusp forms by the constant term `c(0, 0)`) `[memory]`. Here
the module structure on the corpus `Siegel.JacobiForm` and the splitting off of the constant term
in index one.
-/

@[expose] public section

open Complex ModularForm
open UpperHalfPlane hiding I
open scoped Real MatrixGroups

namespace TauTrack.Braiding.JacobiMul

open TauTrack.Siegel

/-! ## A level-one modular form on `ℂ` -/

/-- `g ∘ ofComplex` is holomorphic on the upper half-plane. -/
theorem differentiableAt_modularForm_ofComplex {j : ℤ} (g : ModularForm 𝒮ℒ j) {τ : ℂ}
    (hτ : 0 < τ.im) : DifferentiableAt ℂ (fun τ : ℂ ↦ g (ofComplex τ)) τ := by
  have h := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo g)
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  exact (h τ hτ).differentiableAt (hU.mem_nhds hτ)

/-- `g(γz) = (cz + d)ʲ g(z)` for `γ ∈ SL₂(ℤ)`. -/
theorem modularForm_smul_SL {j : ℤ} (g : ModularForm 𝒮ℒ j) (γ : SL(2, ℤ)) (z : ℍ) :
    g (γ • z) = ((γ 1 0 : ℂ) * z + γ 1 1) ^ j * g z := by
  have hγ : Matrix.SpecialLinearGroup.mapGL ℝ γ ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) := ⟨γ, rfl⟩
  have h := SlashInvariantForm.slash_action_eqn' g hγ z
  have hA : γ • z = (Matrix.SpecialLinearGroup.mapGL ℝ γ) • z := rfl
  rw [hA, h]
  simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]

/-- **The modular law of a level-one form on `ℂ`**:
`g((pτ + q)/(rτ + s)) = (rτ + s)ʲ g(τ)` for `ps − qr = 1`. -/
theorem modularForm_ofComplex_modular {j : ℤ} (g : ModularForm 𝒮ℒ j) (p q r s : ℤ)
    (h : p * s - q * r = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    g (ofComplex ((p * τ + q) / (r * τ + s))) = ((r : ℂ) * τ + s) ^ j * g (ofComplex τ) := by
  let γ : SL(2, ℤ) := ⟨!![p, q; r, s], by rw [Matrix.det_fin_two_of]; exact h⟩
  set τh : ℍ := ⟨τ, hτ⟩
  have hc : (↑(γ • τh) : ℂ) = (p * τ + q) / (r * τ + s) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [γ, τh]
  rw [← hc, ofComplex_apply, ofComplex_apply_of_im_pos hτ, modularForm_smul_SL]
  simp [γ, τh]

/-- `rτ + s ≠ 0` for `ps − qr = 1` and `τ ∈ ℍ`. -/
theorem denom_ne_zero_of_det {p q r s : ℤ} (h : p * s - q * r = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    (r : ℂ) * τ + s ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at him
  rcases mul_eq_zero.mp him with hr | hr
  · have hr' : r = 0 := by exact_mod_cast hr
    subst hr'
    have hre := congrArg Complex.re h0
    simp only [Int.cast_zero, zero_mul, zero_add, Complex.intCast_re, Complex.zero_re] at hre
    have hs : s = 0 := by exact_mod_cast hre
    subst hs
    simp at h
  · linarith

/-! ## The Cauchy product -/

/-- `Σ_{0 ≤ i ≤ n} a(i) c(n − i, r)`: the coefficients of `g·φ` for `g = Σ a(i)qⁱ` and
`φ = Σ c(n, r)qⁿζʳ`. -/
noncomputable def mulCoef (a : ℕ → ℂ) (c : ℤ → ℤ → ℂ) (n r : ℤ) : ℂ :=
  ∑ i ∈ Finset.range (n.toNat + 1), a i * c (n - i) r

theorem mulCoef_zero_zero (a : ℕ → ℂ) (c : ℤ → ℤ → ℂ) : mulCoef a c 0 0 = a 0 * c 0 0 := by
  simp [mulCoef]

/-- **The Cauchy product**: `g(τ)·φ(τ, z)` has coefficients `mulCoef a c`. -/
theorem hasSum_mulCoef {a : ℕ → ℂ} {c : ℤ → ℤ → ℂ} (hneg : ∀ n r, n < 0 → c n r = 0)
    {τ z G F : ℂ}
    (hG : HasSum (fun i : ℕ ↦ a i * cexp (2 * π * I * (i * τ))) G)
    (hF : HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) F) :
    HasSum (fun nr : ℤ × ℤ ↦ mulCoef a c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (G * F) := by
  have hGn : Summable fun i : ℕ ↦ ‖a i * cexp (2 * π * I * (i * τ))‖ :=
    (summable_norm_iff (E := ℂ)).mpr hG.summable
  have hFn : Summable fun nr : ℤ × ℤ ↦
      ‖c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))‖ :=
    (summable_norm_iff (E := ℂ)).mpr hF.summable
  have hS := summable_mul_of_summable_norm
    (f := fun i : ℕ ↦ a i * cexp (2 * π * I * (i * τ)))
    (g := fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) hGn hFn
  have hP := HasSum.mul hG hF hS
  let e : (ℤ × ℤ) × ℕ ≃ ℕ × (ℤ × ℤ) :=
    ⟨fun x ↦ (x.2, (x.1.1 - x.2, x.1.2)), fun y ↦ ((y.2.1 + y.1, y.2.2), y.1),
      fun x ↦ by ext <;> simp, fun y ↦ by ext <;> simp⟩
  have hP' := e.hasSum_iff.mpr hP
  refine hP'.prod_fiberwise fun nr ↦ ?_
  obtain ⟨n, r⟩ := nr
  have hfin : ∀ i ∉ Finset.range (n.toNat + 1),
      (a i * cexp (2 * π * I * (i * τ))) *
        (c (n - i) r * cexp (2 * π * I * (((n - i : ℤ) : ℂ) * τ + r * z))) = 0 := by
    intro i hi
    rw [Finset.mem_range, not_lt] at hi
    rw [hneg _ _ (by omega), zero_mul, mul_zero]
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) hfin
  have hval : ∑ i ∈ Finset.range (n.toNat + 1), (a i * cexp (2 * π * I * (i * τ))) *
      (c (n - i) r * cexp (2 * π * I * (((n - i : ℤ) : ℂ) * τ + r * z))) =
      mulCoef a c n r * cexp (2 * π * I * ((n : ℂ) * τ + r * z)) := by
    rw [mulCoef, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hx : cexp (2 * π * I * ((i : ℂ) * τ)) *
        cexp (2 * π * I * (((n - i : ℤ) : ℂ) * τ + (r : ℂ) * z)) =
        cexp (2 * π * I * ((n : ℂ) * τ + (r : ℂ) * z)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← hx]
    ring
  rw [hval] at h
  exact h

/-- The support condition `r² ≤ 4nm` passes to the product. -/
theorem mulCoef_support {a : ℕ → ℂ} {c : ℤ → ℤ → ℂ} {m : ℤ} (hm : 0 ≤ m)
    (hc : ∀ n r, c n r ≠ 0 → r ^ 2 ≤ 4 * n * m) (n r : ℤ) (h : mulCoef a c n r ≠ 0) :
    r ^ 2 ≤ 4 * n * m := by
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hci : c (n - i) r ≠ 0 := fun h0 ↦ hi (by rw [h0, mul_zero])
  have h1 := hc _ _ hci
  have hi0 : (0 : ℤ) ≤ i := Int.natCast_nonneg i
  nlinarith

/-- For index `m > 0` the support condition forces `c(n, r) = 0` at `n < 0`. -/
theorem coef_eq_zero_of_neg {c : ℤ → ℤ → ℂ} {m : ℤ} (hm : 0 < m)
    (hc : ∀ n r, c n r ≠ 0 → r ^ 2 ≤ 4 * n * m) (n r : ℤ) (hn : n < 0) : c n r = 0 := by
  by_contra h
  have h1 := hc n r h
  nlinarith [sq_nonneg r]

/-- The coefficients of a Jacobi form of index `m` satisfy `c(n, r) ≠ 0 → r² ≤ 4nm`, for any
coefficient function with the expansion (by uniqueness). -/
theorem JacobiForm.coef_support {k m : ℤ} (φ : JacobiForm k m) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (n r : ℤ) (h : c n r ≠ 0) : r ^ 2 ≤ 4 * n * m := by
  obtain ⟨c', hc', hs'⟩ := φ.expansion
  rw [coef_eq_of_hasSum_two hc hs' n r] at h
  exact hc' n r h

/-! ## The product as a Jacobi form -/

/-- **`g·φ` as a Jacobi form**: for `g ∈ M_j(SL₂(ℤ))` and `φ ∈ J_{k,m}`, `m > 0`, the product
`g(τ) φ(τ, z)` is a Jacobi form of weight `K = j + k` and index `m`. -/
noncomputable def mulForm {j k m K : ℤ} (g : ModularForm 𝒮ℒ j) (φ : JacobiForm k m)
    (hm : 0 < m) (hK : K = j + k) : JacobiForm K m where
  toFun τ z := g (ofComplex τ) * φ.toFun τ z
  holo p hp :=
    ((differentiableAt_modularForm_ofComplex g hp).comp p differentiableAt_fst).mul (φ.holo p hp)
  modular p q r s h τ hτ z := by
    rw [φ.modular p q r s h τ hτ z, modularForm_ofComplex_modular g p q r s h hτ, hK,
      zpow_add₀ (denom_ne_zero_of_det h hτ)]
    ring
  elliptic l n τ z := by
    rw [φ.elliptic]
    ring
  expansion := by
    obtain ⟨c, hc, hsum⟩ := φ.expansion
    exact ⟨mulCoef (fun i ↦ (qExpansion 1 g).coeff i) c, mulCoef_support hm.le hc,
      fun τ hτ z ↦ hasSum_mulCoef (coef_eq_zero_of_neg hm hc) (hasSum_modularForm g hτ)
        (hsum τ hτ z)⟩

theorem mulForm_apply {j k m K : ℤ} (g : ModularForm 𝒮ℒ j) (φ : JacobiForm k m) (hm : 0 < m)
    (hK : K = j + k) (τ z : ℂ) : (mulForm g φ hm hK).toFun τ z = g (ofComplex τ) * φ.toFun τ z :=
  rfl

/-- **The coefficients of `g·φ`**: if `φ` has coefficients `c`, then `g·φ` has coefficients
`Σ_{0 ≤ i ≤ n} a(i) c(n − i, r)`, `a(i)` the `q`-expansion coefficients of `g`. -/
theorem hasSum_mulForm {j k m K : ℤ} (g : ModularForm 𝒮ℒ j) (φ : JacobiForm k m) (hm : 0 < m)
    (hK : K = j + k) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) :
    ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ mulCoef (fun i ↦ (qExpansion 1 g).coeff i) c nr.1 nr.2 *
        cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) ((mulForm g φ hm hK).toFun τ z) :=
  fun τ hτ z ↦ hasSum_mulCoef (coef_eq_zero_of_neg hm (JacobiForm.coef_support φ hc))
    (hasSum_modularForm g hτ) (hc τ hτ z)

/-- The `(0, 0)` coefficient of `g·φ` is `a(0) c(0, 0)`. -/
theorem mulForm_coef_zero_zero {j : ℤ} (g : ModularForm 𝒮ℒ j) (c : ℤ → ℤ → ℂ) :
    mulCoef (fun i ↦ (qExpansion 1 g).coeff i) c 0 0 = (qExpansion 1 g).coeff 0 * c 0 0 :=
  mulCoef_zero_zero _ c

/-! ## Index one: splitting off the constant term -/

/-- `indexOneC c` vanishes at negative discriminants. -/
theorem indexOneC_neg {c : ℤ → ℤ → ℂ} (hc : ∀ n r, c n r ≠ 0 → r ^ 2 ≤ 4 * n * 1) {N : ℤ}
    (hN : N < 0) : indexOneC c N = 0 := by
  unfold indexOneC
  split_ifs with h0 h3
  · by_contra h
    have := hc _ _ h
    omega
  · by_contra h
    have := hc _ _ h
    omega
  · rfl

theorem indexOneC_zero (c : ℤ → ℤ → ℂ) : indexOneC c 0 = c 0 0 := by
  simp [indexOneC]

theorem discSupported_indexOneC (c : ℤ → ℤ → ℂ) : DiscSupported (indexOneC c) := by
  intro N hN
  have h0 : ¬ N % 4 = 0 := by omega
  have h3 : ¬ N % 4 = 3 := by omega
  simp [indexOneC, h0, h3]

/-- **The non-cusp part of `J_{k,1}`.** Let `E ∈ J_{4,1}` have coefficients `e` with
`e(0, 0) = 1`, and `g ∈ M_{k−4}` have constant term `1`. For every `φ ∈ J_{k,1}` with coefficients
`c`, the discriminant function of `φ − c(0, 0)·gE` lies in `jacobiCuspCoeffs k`. -/
theorem sub_mem_jacobiCuspCoeffs {k : ℤ} (E : JacobiForm 4 1) {e : ℤ → ℤ → ℂ}
    (he : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ e nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (E.toFun τ z))
    (he0 : e 0 0 = 1) (g : ModularForm 𝒮ℒ (k - 4)) (hg0 : (qExpansion 1 g).coeff 0 = 1)
    (φ : JacobiForm k 1) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) :
    indexOneC c - c 0 0 • indexOneC (mulCoef (fun i ↦ (qExpansion 1 g).coeff i) e) ∈
      jacobiCuspCoeffs k := by
  set ψ : JacobiForm k 1 := mulForm g E one_pos (by ring) with hψ
  set e' : ℤ → ℤ → ℂ := mulCoef (fun i ↦ (qExpansion 1 g).coeff i) e with he'_def
  have he' : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ e' nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (ψ.toFun τ z) := hasSum_mulForm g E one_pos (by ring) he
  have he'00 : e' 0 0 = 1 := by
    rw [he'_def, mulForm_coef_zero_zero, hg0, he0, one_mul]
  have hcs := JacobiForm.coef_support φ hc
  have hes := JacobiForm.coef_support ψ he'
  have key : ∀ n r : ℤ, jc (indexOneC c - c 0 0 • indexOneC e') n r = c n r - c 0 0 * e' n r := by
    intro n r
    have h1 := jc_indexOneC φ hc n r
    have h2 := jc_indexOneC ψ he' n r
    unfold jc at h1 h2 ⊢
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, h2]
  refine ⟨fun N hN ↦ ?_, fun N hN ↦ ?_, fun τ z ↦ φ.toFun τ z - c 0 0 * ψ.toFun τ z,
    fun τ hτ z ↦ ?_, fun τ hτ z ↦ ?_⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases lt_or_eq_of_le hN with hlt | rfl
    · rw [indexOneC_neg hcs hlt, indexOneC_neg hes hlt, mul_zero, sub_zero]
    · rw [indexOneC_zero, indexOneC_zero, he'00, mul_one, sub_self]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [discSupported_indexOneC c N hN, discSupported_indexOneC e' N hN, mul_zero, sub_zero]
  · have h := (hc τ hτ z).sub ((he' τ hτ z).mul_left (c 0 0))
    convert h using 1
    funext nr
    rw [key]
    ring
  · beta_reduce
    rw [JacobiForm.S_law φ hτ, JacobiForm.S_law ψ hτ]
    ring

/-! ## Level-one forms with constant term one -/

/-- For even `w ≥ 0`, `w ≠ 2`, the monomial `E₄ᵃE₆ᵇ`, `4a + 6b = w`, has constant term `1`. -/
theorem exists_modularForm_coeff_zero_eq_one {w : ℤ} (hw : 0 ≤ w) (hev : Even w) (hw2 : w ≠ 2) :
    ∃ g : ModularForm 𝒮ℒ w, (qExpansion 1 g).coeff 0 = 1 := by
  have hab : ∃ a b : ℕ, (a : ℤ) * 4 + b * 6 = w := by
    obtain ⟨t, ht⟩ := hev
    rcases Int.emod_two_eq_zero_or_one t with h | h
    · refine ⟨(w / 4).toNat, 0, ?_⟩
      omega
    · refine ⟨((w - 6) / 4).toNat, 1, ?_⟩
      omega
  obtain ⟨a, b, h⟩ := hab
  refine ⟨TauTrack.S55.mono w a b h, ?_⟩
  rw [TauTrack.S55.qExpansion_mono, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    map_pow, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, TauTrack.S55.E₄_coeff_zero,
    TauTrack.S55.E₆_coeff_zero, one_pow, one_pow, one_mul]

/-- **`J_{k,1} = ℂ·gE + J^cusp_{k,1}`** on coefficients, for every even `k ≥ 4`, `k ≠ 6`, and any
`E ∈ J_{4,1}` with `e(0, 0) = 1`: there is `g ∈ M_{k−4}` with constant term `1` such that every
`φ ∈ J_{k,1}` with coefficients `c` has `c₀ − c(0, 0) c₀^{gE} ∈ jacobiCuspCoeffs k`. -/
theorem exists_sub_mem_jacobiCuspCoeffs {k : ℤ} (hk : 4 ≤ k) (hev : Even k) (hk6 : k ≠ 6)
    (E : JacobiForm 4 1) {e : ℤ → ℤ → ℂ}
    (he : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ e nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (E.toFun τ z))
    (he0 : e 0 0 = 1) :
    ∃ g : ModularForm 𝒮ℒ (k - 4), (qExpansion 1 g).coeff 0 = 1 ∧
      ∀ (φ : JacobiForm k 1) {c : ℤ → ℤ → ℂ},
        (∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
          HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
            (φ.toFun τ z)) →
        indexOneC c - c 0 0 • indexOneC (mulCoef (fun i ↦ (qExpansion 1 g).coeff i) e) ∈
          jacobiCuspCoeffs k := by
  obtain ⟨g, hg0⟩ := exists_modularForm_coeff_zero_eq_one (w := k - 4) (by omega)
    (by obtain ⟨t, ht⟩ := hev; exact ⟨t - 2, by omega⟩) (by omega)
  exact ⟨g, hg0, fun φ _ hc ↦ sub_mem_jacobiCuspCoeffs E he he0 g hg0 φ hc⟩

end TauTrack.Braiding.JacobiMul
