import TauTrack.Corners.FourCurves.Contrast

/-!
# Shioda–Mitani: every positive definite binary form is a transcendental lattice

Let `Q = [a, b, c] = ax² + bxy + cy²` with `a > 0` and `D = b² − 4ac < 0`, and let `τ ∈ ℍ` be the root
of `aτ² + bτ + c = 0`. Shioda and Mitani (1974) showed that the transcendental lattice of
`E_τ × E_{aτ+b}` is `2Q`; every positive definite even binary lattice is therefore the transcendental
lattice of a product of two CM elliptic curves (a "singular abelian surface"). This file proves the
lattice computation in S51's coordinates.

* `cmPoint a b c = (−b + √(4ac − b²) i)/(2a)`, `cmPoint_root`, `cmPoint_im_pos`, `cmPoint'_im_pos`:
  the point exists, and `aτ + b ∈ ℍ` too.
* `mem_hodgeClasses_SM`: **the Hodge classes of `E_τ × E_{aτ+b}` are `x₁₄ = a·x₂₃`,
  `x₃₄ = c·x₁₂ − b·x₂₃`.**
* `u1 = e₂₃ − a e₁₄`, `u2 = −e₁₂ − b e₁₄ + c e₃₄`; `mem_trSM_iff_perp`, `mem_nsSM_iff_perp`:
  `T = NS^⊥`, `NS = T^⊥`; `mem_trSM_iff`: **`u1, u2` is a `ℤ`-basis of `T`**;
  `gram_trSM`: **Gram `[[2a, b], [b, 2c]] = 2Q`**; `inter_self_trSM`: `y² = 2Q(y₂₃, −y₁₂)`.
* `ker_glueSM`, `glueEquivSM`, `index_glue_SM`: **`Λ²ℤ⁴/(NS ⊕ T) ≅ T^∨/T`, of order `|D| = 4ac − b²`**.
* `shiodaMitani`: the summary, for every `a > 0`, `b² < 4ac` (no primitivity needed).

## Self-products carry `Q²`, not `Q`
For a non-principal `Q` the self-product `E_τ × E_τ` does **not** have `T = 2Q`: its transcendental
lattice is twice the square of `Q` in the class group (for `a = 1` this is `PrincipalCM.lean`). At
`D = −20`, `Q = [2, 2, 3]`:
* `mem_hodgeClasses_self`: the Hodge classes of `E_τ × E_τ` for `aτ² + bτ + c = 0` are
  `a x₃₄ = c x₁₂`, `a(x₂₃ − x₁₄) = b x₁₂`.
* `mem_trSelf20_iff`, `gram_trSelf20`: **`T(E_τ × E_τ) = ⟨2⟩ ⊕ ⟨10⟩ = 2[1, 0, 5]`**, the principal
  form, basis `w1 = e₁₄ − e₂₃ − e₃₄`, `w2 − w1`.
* `not_isometric_twenty`: **it is not isometric to `2Q = [[4, 2], [2, 6]]`** (`w1² = 2`, while `2Q`
  has minimum 4); `gram_trSM_twenty`: `E_τ × E_{2τ+2}` has `T = 2Q`.

## Class number one
`classNumberOne`: for `D = −3, −4, −7, −8, −11, −19, −43, −67, −163` (the principal `(b, c)` =
`(1,1), (0,1), (1,2), (0,2), (1,3), (1,5), (1,11), (1,17), (1,41)`), `T(E_τ × E_τ)` has Gram
`[[2, b], [b, 2c]]` and `[Λ²ℤ⁴ : NS ⊕ T] = |D|`. Every form of these discriminants is equivalent
to the principal one (Heegner, Baker, Stark), so this is every `T` of a self-product.
-/

namespace TauTrack.Corners.FourCurves

open TauTrack.S42 TauTrack.S43 TauTrack.S51 TauCeti.Hodge TauCeti.Hodge.StandardWeightOne Sum Complex

variable {a b c : ℤ} {τ : ℂ}

/-! ### The CM point of `[a, b, c]` -/

/-- `(−b + √(4ac − b²) i)/(2a)`. -/
noncomputable def cmPoint (a b c : ℤ) : ℂ :=
  ((-b / (2 * a) : ℝ) : ℂ) + ((Real.sqrt (4 * a * c - b ^ 2) / (2 * a) : ℝ) : ℂ) * Complex.I

theorem cmPoint_im (a b c : ℤ) : (cmPoint a b c).im = Real.sqrt (4 * a * c - b ^ 2) / (2 * a) := by
  simp only [cmPoint, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, add_zero]

theorem cmPoint_im_pos (ha : 0 < a) (hD : b ^ 2 < 4 * a * c) : 0 < (cmPoint a b c).im := by
  rw [cmPoint_im]
  have : (0 : ℝ) < 4 * a * c - b ^ 2 := by
    have : ((b : ℝ)) ^ 2 < 4 * a * c := by exact_mod_cast hD
    linarith
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  positivity

theorem cmPoint_root (ha : a ≠ 0) (hD : b ^ 2 < 4 * a * c) :
    (a : ℂ) * cmPoint a b c ^ 2 + b * cmPoint a b c + c = 0 := by
  set s : ℝ := Real.sqrt (4 * a * c - b ^ 2)
  have hs : s ^ 2 = 4 * a * c - b ^ 2 := by
    rw [Real.sq_sqrt]
    have : ((b : ℝ)) ^ 2 < 4 * a * c := by exact_mod_cast hD
    linarith
  have hs' : (s : ℂ) ^ 2 = 4 * a * c - b ^ 2 := by exact_mod_cast hs
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have ha'' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have h1 : 2 * a * cmPoint a b c + b = s * Complex.I := by
    simp only [cmPoint]
    push_cast
    field_simp
    ring
  have h4 : 4 * (a : ℂ) * (a * cmPoint a b c ^ 2 + b * cmPoint a b c + c) = 0 := by
    linear_combination (2 * a * cmPoint a b c + b + s * Complex.I) * h1 +
      (s : ℂ) ^ 2 * Complex.I_sq - hs'
  have h40 : (4 : ℂ) * a ≠ 0 := mul_ne_zero (by norm_num) ha'
  exact (mul_eq_zero.mp h4).resolve_left h40

/-- `Im(aτ + b) = a·Im τ`. -/
theorem im_aff (a b : ℤ) (τ : ℂ) : ((a : ℂ) * τ + b).im = a * τ.im := by simp

theorem im_aff_ne_zero (ha : a ≠ 0) (hτ : τ.im ≠ 0) : ((a : ℂ) * τ + b).im ≠ 0 := by
  rw [im_aff]
  exact mul_ne_zero (by exact_mod_cast ha) hτ

theorem cmPoint'_im_pos (ha : 0 < a) (hD : b ^ 2 < 4 * a * c) :
    0 < ((a : ℂ) * cmPoint a b c + b).im := by
  rw [im_aff]
  exact mul_pos (by exact_mod_cast ha) (cmPoint_im_pos ha hD)

/-! ### Néron–Severi and `T` of `E_τ × E_{aτ+b}` -/

/-- `x₁₄ = a x₂₃`, `x₃₄ = c x₁₂ − b x₂₃`. -/
def nsSM (a b c : ℤ) : Submodule ℤ L6 where
  carrier := {x | x (inl 2) = a * x (inr 2) ∧ x (inr 0) = c * x (inl 0) - b * x (inr 2)}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, hx1, hy1]; ring
    · simp only [Pi.add_apply, hx2, hy2]; ring
  smul_mem' := by
    rintro m x ⟨hx1, hx2⟩
    refine ⟨?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hx1]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, hx2]; ring

theorem mem_nsSM {x : L6} :
    x ∈ nsSM a b c ↔ x (inl 2) = a * x (inr 2) ∧ x (inr 0) = c * x (inl 0) - b * x (inr 2) :=
  Iff.rfl

/-- **The Hodge classes of `E_τ × E_{aτ+b}`.** -/
theorem mem_hodgeClasses_SM (ha : a ≠ 0) (hτ : τ.im ≠ 0) (h : a * τ ^ 2 + b * τ + c = 0) (x : L6) :
    x ∈ hodgeClasses (hodgeProd τ (a * τ + b) hτ (im_aff_ne_zero ha hτ)) 1 ↔ x ∈ nsSM a b c := by
  rw [mem_hodgeClasses_prod, mem_nsSM]
  have key : τ * (a * τ + b) * x (inl 0) - τ * x (inl 2) + (a * τ + b) * x (inr 2) + x (inr 0) =
      ((x (inr 0) - c * x (inl 0) + b * x (inr 2) : ℤ) : ℂ) +
        ((a * x (inr 2) - x (inl 2) : ℤ) : ℂ) * τ := by
    push_cast
    linear_combination (x (inl 0) : ℂ) * h
  rw [key]
  constructor
  · intro h0
    obtain ⟨h1, h2⟩ := int_add_int_mul_eq_zero hτ h0
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    push_cast
    ring

/-- `y₁₃ = y₂₄ = 0`, `y₃₄ = −c y₁₂`, `y₁₄ = b y₁₂ − a y₂₃`. -/
def trSM (a b c : ℤ) : Submodule ℤ L6 where
  carrier := {y | y (inl 1) = 0 ∧ y (inr 1) = 0 ∧ y (inr 0) = -(c * y (inl 0)) ∧
    y (inl 2) = b * y (inl 0) - a * y (inr 2)}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx1, hx2, hx3, hx4⟩ ⟨hy1, hy2, hy3, hy4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, hx1, hy1, add_zero]
    · simp only [Pi.add_apply, hx2, hy2, add_zero]
    · simp only [Pi.add_apply, hx3, hy3]; ring
    · simp only [Pi.add_apply, hx4, hy4]; ring
  smul_mem' := by
    rintro m x ⟨hx1, hx2, hx3, hx4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hx1, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, hx2, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, hx3]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, hx4]; ring

theorem mem_trSM {y : L6} :
    y ∈ trSM a b c ↔ y (inl 1) = 0 ∧ y (inr 1) = 0 ∧ y (inr 0) = -(c * y (inl 0)) ∧
      y (inl 2) = b * y (inl 0) - a * y (inr 2) :=
  Iff.rfl

/-- `u1 = e₂₃ − a e₁₄`. -/
def u1 (a : ℤ) : L6 := Sum.elim ![0, 0, -a] ![0, 0, 1]

/-- `u2 = −e₁₂ − b e₁₄ + c e₃₄`. -/
def u2 (b c : ℤ) : L6 := Sum.elim ![-1, 0, -b] ![c, 0, 0]

theorem u1_mem : u1 a ∈ trSM a b c := by
  rw [mem_trSM]; simp [u1]

theorem u2_mem : u2 b c ∈ trSM a b c := by
  rw [mem_trSM]; simp [u2]

/-- **`T = NS^⊥`.** -/
theorem mem_trSM_iff_perp (y : L6) : y ∈ trSM a b c ↔ ∀ x ∈ nsSM a b c, inter x y = 0 := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ x ⟨g1, g2⟩
    rw [inter_apply, h1, h2, h3, h4, g1, g2]
    ring
  · intro h
    have e1 := h (Sum.elim ![0, 1, 0] ![0, 0, 0]) (by rw [mem_nsSM]; simp)
    have e2 := h (Sum.elim ![0, 0, 0] ![0, 1, 0]) (by rw [mem_nsSM]; simp)
    have e3 := h (Sum.elim ![1, 0, 0] ![c, 0, 0]) (by rw [mem_nsSM]; simp)
    have e4 := h (Sum.elim ![0, 0, a] ![-b, 0, 1]) (by rw [mem_nsSM]; simp)
    simp [inter_apply] at e1 e2 e3 e4
    exact ⟨e2, e1, by linarith, by linarith⟩

theorem inter_u1 (x : L6) : inter x (u1 a) = a * x (inr 2) - x (inl 2) := by
  rw [inter_apply]; simp [u1]; ring

theorem inter_u2 (x : L6) : inter x (u2 b c) = x (inr 0) - c * x (inl 0) + b * x (inr 2) := by
  rw [inter_apply]; simp [u2]; ring

/-- **`NS = T^⊥`.** -/
theorem mem_nsSM_iff_perp (x : L6) : x ∈ nsSM a b c ↔ ∀ y ∈ trSM a b c, inter x y = 0 := by
  constructor
  · intro hx y hy
    exact (mem_trSM_iff_perp y).mp hy x hx
  · intro h
    have h1 := h _ u1_mem
    have h2 := h _ (u2_mem (a := a))
    rw [inter_u1] at h1
    rw [inter_u2] at h2
    exact ⟨by linarith, by linarith⟩

/-- **`u1, u2` is a `ℤ`-basis of `T`**: `y = y₂₃·u1 − y₁₂·u2`. -/
theorem mem_trSM_iff (y : L6) :
    y ∈ trSM a b c ↔ y = y (inr 2) • u1 a + (-y (inl 0)) • u2 b c := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    funext i
    rcases i with j | j <;> fin_cases j <;> simp [u1, u2, h1, h2, h3, h4] <;> ring
  · intro hy
    rw [hy]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ u1_mem) (Submodule.smul_mem _ _ u2_mem)

/-- **The Gram matrix of `T(E_τ × E_{aτ+b})` is `2Q = [[2a, b], [b, 2c]]`.** -/
theorem gram_trSM : gram ![u1 a, u2 b c] = !![2 * a, b; b, 2 * c] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gram, inter_apply, u1, u2] <;> ring

/-- **`(m u1 + n u2)² = 2Q(m, n)`.** -/
theorem inter_self_SMBasis (m n : ℤ) :
    inter (m • u1 a + n • u2 b c) (m • u1 a + n • u2 b c) = 2 * (a * m ^ 2 + b * m * n + c * n ^ 2) := by
  rw [inter_apply]; simp [u1, u2]; ring

theorem inter_self_trSM {y : L6} (hy : y ∈ trSM a b c) :
    inter y y = 2 * (a * y (inr 2) ^ 2 + b * y (inr 2) * (-y (inl 0)) + c * (-y (inl 0)) ^ 2) := by
  rw [(mem_trSM_iff y).mp hy, inter_self_SMBasis]
  simp [u1, u2]

/-- `T ≅ ℤ²` by `y ↦ (y₂₃, −y₁₂)`. -/
def trSMEquiv (a b c : ℤ) : trSM a b c ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun y := ![y.1 (inr 2), -y.1 (inl 0)]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' m x := by ext i; fin_cases i <;> simp
  invFun v := ⟨v 0 • u1 a + v 1 • u2 b c,
    Submodule.add_mem _ (Submodule.smul_mem _ _ u1_mem) (Submodule.smul_mem _ _ u2_mem)⟩
  left_inv y := by
    apply Subtype.ext
    conv_rhs => rw [(mem_trSM_iff y.1).mp y.2]
    simp
  right_inv v := by
    ext i; fin_cases i <;> simp [u1, u2]

theorem finrank_trSM : Module.finrank ℤ (trSM a b c) = 2 := by
  rw [(trSMEquiv a b c).finrank_eq, Module.finrank_fin_fun]

/-! ### The glue -/

/-- The Gram matrix `2Q`. -/
def smGram (a b c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![2 * a, b; b, 2 * c]

/-- `T^∨/T = ℤ²/2Qℤ²`. -/
abbrev discSM (a b c : ℤ) := (Fin 2 → ℤ) ⧸ LinearMap.range (Matrix.toLin' (smGram a b c))

/-- `x ↦ (x·u1, x·u2)`. -/
def glueVecSM (a b c : ℤ) : L6 →ₗ[ℤ] (Fin 2 → ℤ) := LinearMap.pi ![interL (u1 a), interL (u2 b c)]

theorem glueVecSM_apply (x : L6) : glueVecSM a b c x = ![inter x (u1 a), inter x (u2 b c)] := by
  ext i
  fin_cases i <;> rfl

/-- The glue map `Λ²ℤ⁴ → T^∨/T`. -/
def glueSM (a b c : ℤ) : L6 →ₗ[ℤ] discSM a b c := (LinearMap.range _).mkQ ∘ₗ glueVecSM a b c

theorem glueVecSM_tr (m n : ℤ) :
    glueVecSM a b c (m • u1 a + n • u2 b c) = Matrix.toLin' (smGram a b c) ![m, n] := by
  ext i
  fin_cases i <;>
    simp [glueVecSM_apply, inter_apply, u1, u2, smGram, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;>
    ring

theorem glueVecSM_eq_zero_iff (x : L6) : glueVecSM a b c x = 0 ↔ x ∈ nsSM a b c := by
  rw [mem_nsSM]
  constructor
  · intro h0
    have h1 := congrFun h0 0
    have h2 := congrFun h0 1
    simp [glueVecSM_apply, inter_u1, inter_u2] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    ext i
    fin_cases i <;> simp [glueVecSM_apply, inter_u1, inter_u2, h1, h2]

theorem glueVecSM_surjective : Function.Surjective (glueVecSM a b c) := by
  intro v
  refine ⟨Sum.elim ![0, 0, -v 0] ![v 1, 0, 0], ?_⟩
  ext i
  fin_cases i <;> simp [glueVecSM_apply, inter_u1, inter_u2]

theorem glueSM_surjective : Function.Surjective (glueSM a b c) :=
  (Submodule.mkQ_surjective _).comp glueVecSM_surjective

/-- **The kernel of the glue map is `NS ⊕ T`.** -/
theorem ker_glueSM : LinearMap.ker (glueSM a b c) = nsSM a b c ⊔ trSM a b c := by
  ext x
  rw [LinearMap.mem_ker, glueSM, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, Submodule.mem_sup]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨x - (v 0 • u1 a + v 1 • u2 b c), ?_, v 0 • u1 a + v 1 • u2 b c,
      Submodule.add_mem _ (Submodule.smul_mem _ _ u1_mem) (Submodule.smul_mem _ _ u2_mem),
      sub_add_cancel _ _⟩
    rw [← glueVecSM_eq_zero_iff, map_sub, glueVecSM_tr, ← hv]
    have : (![v 0, v 1] : Fin 2 → ℤ) = v := by ext i; fin_cases i <;> rfl
    rw [this, sub_self]
  · rintro ⟨n, hn, t, ht, rfl⟩
    refine ⟨![t (inr 2), -t (inl 0)], ?_⟩
    rw [map_add, (glueVecSM_eq_zero_iff n).mpr hn, zero_add, (mem_trSM_iff t).mp ht, glueVecSM_tr]
    simp [u1, u2]

/-- **`Λ²ℤ⁴/(NS ⊕ T) ≅ T^∨/T`.** -/
noncomputable def glueEquivSM (a b c : ℤ) : (L6 ⧸ (nsSM a b c ⊔ trSM a b c)) ≃ₗ[ℤ] discSM a b c :=
  (Submodule.quotEquivOfEq _ _ ker_glueSM.symm).trans
    ((glueSM a b c).quotKerEquivOfSurjective glueSM_surjective)

theorem smGram_injective (hD : b ^ 2 < 4 * a * c) :
    Function.Injective (Matrix.toLin' (smGram a b c)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp [smGram, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hne : 4 * a * c - b ^ 2 ≠ 0 := by linarith
  have hv1 : v 1 = 0 := by
    have : (4 * a * c - b ^ 2) * v 1 = 0 := by linear_combination 2 * a * h1 - b * h0
    exact (mul_eq_zero.mp this).resolve_left hne
  have hv0 : v 0 = 0 := by
    have : (4 * a * c - b ^ 2) * v 0 = 0 := by linear_combination 2 * c * h0 - b * h1
    exact (mul_eq_zero.mp this).resolve_left hne
  ext i; fin_cases i
  · exact hv0
  · exact hv1

/-- **`|T^∨/T| = 4ac − b² = |D|`.** -/
theorem card_discSM (hD : b ^ 2 < 4 * a * c) :
    Nat.card (discSM a b c) = (4 * a * c - b ^ 2).natAbs := by
  set N := LinearMap.range (Matrix.toLin' (smGram a b c))
  let e : (Fin 2 → ℤ) ≃ₗ[ℤ] N := LinearEquiv.ofInjective _ (smGram_injective hD)
  have h := Submodule.natAbs_det_equiv N e
  have hcomp : N.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e : (Fin 2 → ℤ) →+ N) =
      Matrix.toLin' (smGram a b c) := by
    apply LinearMap.ext
    intro v
    rfl
  rw [hcomp, LinearMap.det_toLin'] at h
  rw [← h, smGram, Matrix.det_fin_two_of]
  congr 1
  ring

/-- **`[Λ²ℤ⁴ : NS ⊕ T] = |D|`.** -/
theorem index_glue_SM (hD : b ^ 2 < 4 * a * c) :
    (nsSM a b c ⊔ trSM a b c).toAddSubgroup.index = (4 * a * c - b ^ 2).natAbs := by
  rw [← card_discSM hD, AddSubgroup.index]
  exact Nat.card_congr (glueEquivSM a b c).toAddEquiv.toEquiv

/-- **Shioda–Mitani.** For `a > 0` and `b² < 4ac` there is `τ ∈ ℍ` with `aτ² + bτ + c = 0` and
`aτ + b ∈ ℍ`; the Hodge classes of `E_τ × E_{aτ+b}` are `nsSM a b c`, its transcendental lattice
`NS^⊥` is `trSM a b c`, with `ℤ`-basis `u1, u2` of Gram matrix `2Q = [[2a, b], [b, 2c]]`, and
`[Λ²ℤ⁴ : NS ⊕ T] = 4ac − b²`. -/
theorem shiodaMitani (ha : 0 < a) (hD : b ^ 2 < 4 * a * c) :
    ∃ τ : ℂ, ∃ hτ : τ.im ≠ 0, 0 < τ.im ∧ 0 < ((a : ℂ) * τ + b).im ∧ a * τ ^ 2 + b * τ + c = 0 ∧
      (∀ x, x ∈ hodgeClasses (hodgeProd τ (a * τ + b) hτ (im_aff_ne_zero ha.ne' hτ)) 1 ↔
        x ∈ nsSM a b c) ∧
      (∀ y, y ∈ trSM a b c ↔
        ∀ x ∈ hodgeClasses (hodgeProd τ (a * τ + b) hτ (im_aff_ne_zero ha.ne' hτ)) 1,
          inter x y = 0) ∧
      (∀ y, y ∈ trSM a b c ↔ ∃ m n : ℤ, y = m • u1 a + n • u2 b c) ∧
      gram ![u1 a, u2 b c] = !![2 * a, b; b, 2 * c] ∧
      (nsSM a b c ⊔ trSM a b c).toAddSubgroup.index = (4 * a * c - b ^ 2).natAbs := by
  have hroot := cmPoint_root ha.ne' hD
  have hτ := (cmPoint_im_pos ha hD).ne'
  refine ⟨cmPoint a b c, hτ, cmPoint_im_pos ha hD, cmPoint'_im_pos ha hD, hroot,
    mem_hodgeClasses_SM ha.ne' hτ hroot, fun y ↦ ?_, fun y ↦ ?_, gram_trSM, index_glue_SM hD⟩
  · rw [mem_trSM_iff_perp]
    simp only [mem_hodgeClasses_SM ha.ne' hτ hroot]
  · constructor
    · intro hy; exact ⟨_, _, (mem_trSM_iff y).mp hy⟩
    · rintro ⟨m, n, rfl⟩
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ u1_mem) (Submodule.smul_mem _ _ u2_mem)

/-! ### Self-products: `D = −20` -/

/-- The Hodge classes of `E_τ × E_τ` for `aτ² + bτ + c = 0`: `a x₃₄ = c x₁₂`,
`a(x₂₃ − x₁₄) = b x₁₂`. -/
def nsSelf (a b c : ℤ) : Submodule ℤ L6 where
  carrier := {x | a * x (inr 0) = c * x (inl 0) ∧ a * (x (inr 2) - x (inl 2)) = b * x (inl 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply]; linear_combination hx1 + hy1
    · simp only [Pi.add_apply]; linear_combination hx2 + hy2
  smul_mem' := by
    rintro m x ⟨hx1, hx2⟩
    refine ⟨?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination m * hx1
    · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination m * hx2

theorem mem_nsSelf {x : L6} : x ∈ nsSelf a b c ↔
    a * x (inr 0) = c * x (inl 0) ∧ a * (x (inr 2) - x (inl 2)) = b * x (inl 0) := Iff.rfl

theorem mem_hodgeClasses_self (ha : a ≠ 0) (hτ : τ.im ≠ 0) (h : a * τ ^ 2 + b * τ + c = 0)
    (x : L6) : x ∈ hodgeClasses (hodgeProd τ τ hτ hτ) 1 ↔ x ∈ nsSelf a b c := by
  rw [mem_hodgeClasses_prod, mem_nsSelf]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have key : (a : ℂ) * (τ * τ * x (inl 0) - τ * x (inl 2) + τ * x (inr 2) + x (inr 0)) =
      ((a * x (inr 0) - c * x (inl 0) : ℤ) : ℂ) +
        ((a * (x (inr 2) - x (inl 2)) - b * x (inl 0) : ℤ) : ℂ) * τ := by
    push_cast
    linear_combination (x (inl 0) : ℂ) * h
  constructor
  · intro h0
    rw [h0, mul_zero] at key
    obtain ⟨h1, h2⟩ := int_add_int_mul_eq_zero hτ key.symm
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have : (a : ℂ) * (τ * τ * x (inl 0) - τ * x (inl 2) + τ * x (inr 2) + x (inr 0)) = 0 := by
      rw [key, h1, h2]; simp
    exact (mul_eq_zero.mp this).resolve_left ha'

/-- `T(E_τ × E_τ) = NS^⊥`. -/
def trSelf (a b c : ℤ) : Submodule ℤ L6 where
  carrier := {y | ∀ x ∈ nsSelf a b c, inter x y = 0}
  zero_mem' := by
    intro x _
    rw [inter_apply]; simp
  add_mem' := by
    intro y y' hy hy' x hx
    rw [inter_add_right, hy x hx, hy' x hx, add_zero]
  smul_mem' := by
    intro m y hy x hx
    rw [inter_smul_right, hy x hx, mul_zero]

/-- `w1 = e₁₄ − e₂₃ − e₃₄`. -/
def w1 : L6 := Sum.elim ![0, 0, 1] ![-1, 0, -1]

/-- `w2 = 2e₁₂ − 3e₃₄`. -/
def w2 : L6 := Sum.elim ![2, 0, 0] ![-3, 0, 0]

theorem mem_trSelf20 {y : L6} : y ∈ trSelf 2 2 3 ↔
    y (inl 1) = 0 ∧ y (inr 1) = 0 ∧ y (inr 2) = -y (inl 2) ∧
      2 * y (inr 0) = -(3 * y (inl 0)) - 2 * y (inl 2) := by
  constructor
  · intro h
    have e1 := h (Sum.elim ![0, 1, 0] ![0, 0, 0]) (by rw [mem_nsSelf]; simp)
    have e2 := h (Sum.elim ![0, 0, 0] ![0, 1, 0]) (by rw [mem_nsSelf]; simp)
    have e3 := h (Sum.elim ![0, 0, 1] ![0, 0, 1]) (by rw [mem_nsSelf]; simp)
    have e4 := h (Sum.elim ![2, 0, 0] ![3, 0, 2]) (by rw [mem_nsSelf]; simp)
    simp [inter_apply] at e1 e2 e3 e4
    exact ⟨e2, e1, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩ x ⟨g1, g2⟩
    have h5 : 2 * inter x y = 0 := by
      rw [inter_apply, h1, h2, h3]
      linear_combination (-x (inl 0)) * h4 - y (inl 0) * g1 - y (inl 2) * g2
    linarith

theorem w1_mem : w1 ∈ trSelf 2 2 3 := by
  rw [mem_trSelf20]; simp [w1]

theorem w2_mem : w2 ∈ trSelf 2 2 3 := by
  rw [mem_trSelf20]; simp [w2]

/-- **`w1, w2` is a `ℤ`-basis of `T(E_τ × E_τ)` at `Q = [2, 2, 3]`.** -/
theorem mem_trSelf20_iff (y : L6) : y ∈ trSelf 2 2 3 ↔ ∃ m n : ℤ, y = m • w1 + n • w2 := by
  constructor
  · intro hy
    obtain ⟨h1, h2, h3, h4⟩ := mem_trSelf20.mp hy
    obtain ⟨t, ht⟩ : 2 ∣ y (inl 0) := by omega
    refine ⟨y (inl 2), t, ?_⟩
    funext i
    rcases i with j | j <;> fin_cases j <;> simp [w1, w2, h1, h2, h3, ht] <;> omega
  · rintro ⟨m, n, rfl⟩
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ w1_mem) (Submodule.smul_mem _ _ w2_mem)

theorem gram_trSelf20_raw : gram ![w1, w2] = !![2, 2; 2, 12] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gram, inter_apply, w1, w2]

/-- **`T(E_τ × E_τ) = ⟨2⟩ ⊕ ⟨10⟩ = 2[1, 0, 5]`** at `Q = [2, 2, 3]`: the principal form of
discriminant `−20`, which is `Q²` in the class group. -/
theorem gram_trSelf20 : gram ![w1, w2 - w1] = !![2, 0; 0, 10] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gram, inter_apply, w1, w2]

/-- The CM point of `Q = [2, 2, 3]`, `τ = (−1 + √5 i)/2`. -/
theorem twenty_root : ((2 : ℤ) : ℂ) * cmPoint 2 2 3 ^ 2 + ((2 : ℤ) : ℂ) * cmPoint 2 2 3 +
    ((3 : ℤ) : ℂ) = 0 :=
  cmPoint_root (by norm_num) (by norm_num)

theorem twenty_im_ne_zero : (cmPoint 2 2 3).im ≠ 0 := (cmPoint_im_pos (by norm_num) (by norm_num)).ne'

/-- `trSelf 2 2 3` is the transcendental lattice of `E_τ × E_τ`. -/
theorem mem_trSelf20_iff_perp_hodge (y : L6) :
    y ∈ trSelf 2 2 3 ↔
      ∀ x ∈ hodgeClasses (hodgeProd _ _ twenty_im_ne_zero twenty_im_ne_zero) 1, inter x y = 0 := by
  simp only [mem_hodgeClasses_self (by norm_num) twenty_im_ne_zero twenty_root]
  rfl

/-- `2Q = [[4, 2], [2, 6]]` has minimum 4. -/
theorem twoQ_twenty_ge (m n : ℤ) (h : m ≠ 0 ∨ n ≠ 0) :
    4 ≤ 2 * (2 * m ^ 2 + 2 * m * n + 3 * n ^ 2) := by
  rcases h with h | h
  · by_cases hn : n = 0
    · subst hn
      have := sq_pos_of_ne_zero h
      nlinarith
    · have := sq_pos_of_ne_zero hn
      nlinarith [sq_nonneg (m + n), sq_nonneg m]
  · have := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg (m + n), sq_nonneg m]

/-- **`T(E_τ × E_τ)` is not `2Q`** at `Q = [2, 2, 3]`: no map to `ℤ²` carries `y²` to `2Q`, since
`w1² = 2`. -/
theorem not_isometric_twenty :
    ¬ ∃ f : trSelf 2 2 3 → (Fin 2 → ℤ), ∀ y : trSelf 2 2 3,
      inter y.1 y.1 = 2 * (2 * f y 0 ^ 2 + 2 * f y 0 * f y 1 + 3 * f y 1 ^ 2) := by
  rintro ⟨f, hf⟩
  have h := hf ⟨w1, w1_mem⟩
  have hw : inter w1 w1 = 2 := by simp [inter_apply, w1]
  rw [hw] at h
  set m := f ⟨w1, w1_mem⟩ 0
  set n := f ⟨w1, w1_mem⟩ 1
  by_cases hmn : m = 0 ∧ n = 0
  · rw [hmn.1, hmn.2] at h; norm_num at h
  · have := twoQ_twenty_ge m n (by tauto)
    omega

/-- `E_τ × E_{2τ+2}` has `T = 2Q = [[4, 2], [2, 6]]` (Shioda–Mitani). -/
theorem gram_trSM_twenty : gram ![u1 2, u2 2 3] = !![4, 2; 2, 6] :=
  gram_trSM.trans (by norm_num)

/-! ### Class number one -/

/-- **The nine discriminants of class number one.** For the principal `(b, c)` of
`D = −3, −4, −7, −8, −11, −19, −43, −67, −163`, `T(E_τ × E_τ)` has Gram `[[2, b], [b, 2c]]`
(`gram_trBasis`) and `[Λ²ℤ⁴ : NS ⊕ T] = |D|`. -/
theorem classNumberOne :
    (nsPrin 1 1 ⊔ trPrin 1 1).toAddSubgroup.index = 3 ∧
      (nsPrin 0 1 ⊔ trPrin 0 1).toAddSubgroup.index = 4 ∧
      (nsPrin 1 2 ⊔ trPrin 1 2).toAddSubgroup.index = 7 ∧
      (nsPrin 0 2 ⊔ trPrin 0 2).toAddSubgroup.index = 8 ∧
      (nsPrin 1 3 ⊔ trPrin 1 3).toAddSubgroup.index = 11 ∧
      (nsPrin 1 5 ⊔ trPrin 1 5).toAddSubgroup.index = 19 ∧
      (nsPrin 1 11 ⊔ trPrin 1 11).toAddSubgroup.index = 43 ∧
      (nsPrin 1 17 ⊔ trPrin 1 17).toAddSubgroup.index = 67 ∧
      (nsPrin 1 41 ⊔ trPrin 1 41).toAddSubgroup.index = 163 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (index_glue_principal (by norm_num)).trans (by norm_num)

end TauTrack.Corners.FourCurves
