import TauTrack.HodgeRho.EisensteinEnd
import TauTrack.HodgeRho.TateRho
import TauTrack.S75.ArithmeticLadder
import TauTrack.Zeta12.MixedProduct
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange

/-!
# `End(E_i) = ℤ[i]` and `Hom(E_i, E_ρ) = 0` in characteristic `0`

The Gaussian twin of `EisensteinEnd.lean`, and the vanishing of the cross `Hom` as morphisms.

## `End(E_i) = ℤ[i]`

For `y² = x³ + a₄x` over a field of characteristic `0` containing `i`, Tau Ceti's
`gaussianIntCMAction` gives `ℤ[i] ↪ End(E)`, normalised by
`pullbackDifferential_gaussianIntCMAction_invariantDifferential`: `c([a + bi]) = a + bi`
(`diffConst_gauss`). The argument of `EisensteinEnd` gives the rest.

* `int_eq_zero_of_add_mul_I`: `1, i` are independent over `ℤ` (`A + Bi = 0` gives `A² + B² = 0`).
* `even_of_sq_add_sq_eq`: `t² + k² = 4d` forces `t` and `k` even.
* `exists_gaussInt_of_quadratic`: **an element `γ` with monic integral quadratic relations for
  `γ` and for `γ + i` lies in `ℤ[i]`**. From the two relations `(w + 2i)γ = u + t'i`, so
  `Nγ = P + Qi` with `N = w² + 4`; then `γ = a + bi` with `a, b ∈ ℚ`, `b(2a − t) = 0`, and either
  `b = 0` (then `a` is a root of `X² − tX + d`) or `2a = t`, `(2b)² = 4d − t²`, and parity.
* `gaussCM_surjective`, `gaussHomEquiv`: **`ℤ[i] ≅ End(E)`** (`c(f)` and `c(f + [i])` satisfy
  the relations `f² = tr(f)f − deg f`, Tau Ceti's `Hom.mul_self_eq_polar_smul_sub_degree`, and
  `c` is injective in characteristic `0`); `finrank_end_gauss`: rank `2`.

## `Hom(E_i, E_ρ) = 0`

* `diffConst₂`: the differential constant of a morphism `W₁ → W₂`, `f^*ω₂ = c(f)ω₁`;
  multiplicative under composition (`diffConst₂_comp`), `c(f̂ ∘ f) = deg f`
  (`diffConst₂_dual_comp_self`, Tau Ceti's `Hom.dual_comp_self`).
* `hom_eq_zero_of_gauss_eis`: **every morphism from `y² = x³ + a₄x` to `y² + a₃y = x³ + a₆` over a
  field of characteristic `0` containing `i` and `ζ₃` is `0`.** For `f ≠ 0`, `g = f ∘ [i] ∘ f̂`
  is an endomorphism of `E_ρ` with `c(g) = i·deg f`, and `End(E_ρ) = ℤ[ρ]`
  (`eisHom_surjective`) gives `i·deg f = a + bζ`. Squaring, `(a + bζ)² = −deg²`, which has no
  solution with `deg f ≠ 0` (`1, ζ` independent; `deg² = 3a²` forces `a = 0`).
* `hom_curve32_curve27_eq_zero`: **`Hom(E_i, E_ρ) = 0` over every field of characteristic `0`**
  for `E_i : y² = x³ − x` (32a) and `E_ρ : y² + y = x³` (27a3): base change to the algebraic
  closure (`Hom.map_eq_zero_iff`), where `i` and `ζ₃` exist.

Classical: Silverman, *AEC* III.6 (dual isogeny), III.9 (End in characteristic `0`), III.5
(invariant differential); the curves are not isogenous because their CM fields differ.
-/

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine

namespace TauTrack.HodgeRho

/-! ### The differential constant of a morphism -/

section Constant₂

variable {K : Type*} [Field K] (V V' : WeierstrassCurve.Affine K) [V.IsElliptic] [V'.IsElliptic]

/-- **The differential constant** of `f : V → V'`: `f^*ω' = c(f)·ω`. -/
noncomputable def diffConst₂ (f : Hom V V') : K :=
  (Hom.existsUnique_pullbackDifferential_invariantDifferential_eq_smul f).exists.choose

theorem diffConst₂_spec (f : Hom V V') :
    f.pullbackDifferential (invariantDifferential V') =
      diffConst₂ V V' f • invariantDifferential V :=
  (Hom.existsUnique_pullbackDifferential_invariantDifferential_eq_smul f).exists.choose_spec

theorem diffConst₂_eq {f : Hom V V'} {c : K}
    (h : f.pullbackDifferential (invariantDifferential V') = c • invariantDifferential V) :
    diffConst₂ V V' f = c :=
  (Hom.existsUnique_pullbackDifferential_invariantDifferential_eq_smul f).unique
    (diffConst₂_spec V V' f) h

theorem diffConst₂_self (f : Hom V V) : diffConst₂ V V f = diffConstHom V f := rfl

theorem diffConst₂_comp (V'' : WeierstrassCurve.Affine K) [V''.IsElliptic] (g : Hom V' V'')
    (f : Hom V V') : diffConst₂ V V'' (g.comp f) = diffConst₂ V' V'' g * diffConst₂ V V' f :=
  diffConst₂_eq V V'' (by
    rw [Hom.pullbackDifferential_comp, LinearMap.comp_apply, diffConst₂_spec V' V'' g,
      LinearMap.map_smul, diffConst₂_spec V V' f, smul_smul])

theorem diffConst₂_nsmul_id (n : ℕ) : diffConst₂ V V (n • Hom.id V) = n :=
  diffConst₂_eq V V (by
    rw [← natCast_zsmul, Hom.pullbackDifferential_zsmul_id_invariantDifferential, natCast_zsmul,
      Nat.cast_smul_eq_nsmul])

/-- **`c(f̂ ∘ f) = deg f`.** -/
theorem diffConst₂_dual_comp_self (f : Hom V V') :
    diffConst₂ V' V f.dual * diffConst₂ V V' f = f.degree := by
  rw [← diffConst₂_comp, Hom.dual_comp_self, diffConst₂_nsmul_id]

end Constant₂

/-! ### The arithmetic of `ℤ[i]` -/

section Arithmetic

variable {K : Type*} [Field K] [CharZero K] {i : K}

/-- **`1, i` are independent over `ℤ`.** -/
theorem int_eq_zero_of_add_mul_I (hi : i ^ 2 = -1) {A B : ℤ} (h : (A : K) + B * i = 0) :
    A = 0 ∧ B = 0 := by
  have hK : ((A ^ 2 + B ^ 2 : ℤ) : K) = 0 := by
    push_cast
    linear_combination (A - B * i) * h + (B : K) ^ 2 * hi
  have hZ : A ^ 2 + B ^ 2 = 0 := by exact_mod_cast hK
  constructor
  · nlinarith [sq_nonneg A, sq_nonneg B]
  · nlinarith [sq_nonneg A, sq_nonneg B]

/-- `t² + k² = 4d` forces `t` and `k` even. -/
theorem even_of_sq_add_sq_eq {t k d : ℤ} (h : t ^ 2 + k ^ 2 = 4 * d) : Even t ∧ Even k := by
  rcases Int.even_or_odd t with ht | ⟨m, rfl⟩ <;> rcases Int.even_or_odd k with hk | ⟨n, rfl⟩
  · exact ⟨ht, hk⟩
  · obtain ⟨m, rfl⟩ := ht
    have : 4 * (d - m ^ 2 - n ^ 2 - n) = 1 := by linear_combination -h
    omega
  · obtain ⟨n, rfl⟩ := hk
    have : 4 * (d - m ^ 2 - m - n ^ 2) = 1 := by linear_combination -h
    omega
  · have : 4 * (d - m ^ 2 - m - n ^ 2 - n) = 2 := by linear_combination -h
    omega

/-- **An element with two integral quadratic relations, for `γ` and `γ + i`, lies in `ℤ[i]`.** -/
theorem exists_gaussInt_of_quadratic (hi : i ^ 2 = -1) {γ : K} {t d t' d' : ℤ}
    (h1 : γ * γ = t * γ - d) (h2 : (γ + i) * (γ + i) = t' * (γ + i) - d') :
    ∃ a b : ℤ, γ = a + b * i := by
  set w : ℤ := t - t'
  set u : ℤ := 1 + d - d'
  set N : ℤ := w ^ 2 + 4 with hNdef
  set P : ℤ := u * w + 2 * t'
  set Q : ℤ := t' * w - 2 * u
  have hN : 0 < N := by positivity
  have hNK : (N : K) ≠ 0 := by exact_mod_cast hN.ne'
  -- `Nγ = P + Qi`
  have hγN : γ * N = P + Q * i := by
    simp only [hNdef, w, u, P, Q]
    push_cast
    linear_combination ((t : K) - t' - 2 * i) * (h2 - h1) +
      (4 * γ - 2 * t' - ((t : K) - t') + 2 * i) * hi
  -- the coefficients of `1` and `i`
  set A : ℤ := P ^ 2 - Q ^ 2 - t * N * P + d * N ^ 2
  set B : ℤ := 2 * P * Q - t * N * Q
  have hAB : (A : K) + B * i = 0 := by
    simp only [A, B]
    push_cast
    linear_combination (N : K) ^ 2 * h1 - (γ * N + P + Q * i - t * N) * hγN - (Q : K) ^ 2 * hi
  obtain ⟨hA, hB⟩ := int_eq_zero_of_add_mul_I hi hAB
  -- over `ℚ`, with `a = P/N` and `b = Q/N`
  have hNQ : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨a, hP⟩ : ∃ a : ℚ, (P : ℚ) = a * N := ⟨P / N, by rw [div_mul_cancel₀ _ hNQ]⟩
  obtain ⟨b, hQ⟩ : ∃ b : ℚ, (Q : ℚ) = b * N := ⟨Q / N, by rw [div_mul_cancel₀ _ hNQ]⟩
  have hN2 : (N : ℚ) ^ 2 ≠ 0 := pow_ne_zero _ hNQ
  have hAq : a ^ 2 - b ^ 2 - t * a + d = 0 := by
    have : ((A : ℤ) : ℚ) = 0 := by exact_mod_cast hA
    simp only [A] at this
    push_cast at this
    rw [hP, hQ] at this
    apply (mul_left_inj' hN2).mp
    linear_combination this
  have hBq : b * (2 * a - t) = 0 := by
    have : ((B : ℤ) : ℚ) = 0 := by exact_mod_cast hB
    simp only [B] at this
    push_cast at this
    rw [hP, hQ] at this
    apply (mul_left_inj' hN2).mp
    linear_combination this
  -- `a` and `b` are integers
  obtain ⟨n, m, hn, hm⟩ : ∃ n m : ℤ, (n : ℚ) = a ∧ (m : ℚ) = b := by
    rcases mul_eq_zero.mp hBq with h0 | h0
    · obtain ⟨n, hn⟩ := exists_int_of_monic_quadratic (s := t) (e := d) (x := a)
        (by rw [h0] at hAq; linear_combination hAq)
      exact ⟨n, 0, hn, by rw [h0, Int.cast_zero]⟩
    · have ha' : a = t / 2 := by linear_combination h0 / 2
      rw [ha'] at hAq
      obtain ⟨k, hk⟩ := exists_int_of_monic_quadratic (s := 0) (e := t ^ 2 - 4 * d) (x := 2 * b)
        (by push_cast; linear_combination (-4 : ℚ) * hAq)
      have hk2 : t ^ 2 + k ^ 2 = 4 * d := by
        have : (t : ℚ) ^ 2 + (k : ℚ) ^ 2 = 4 * d := by
          rw [hk]
          linear_combination (-4 : ℚ) * hAq
        exact_mod_cast this
      obtain ⟨⟨r, hr⟩, ⟨q, hq⟩⟩ := even_of_sq_add_sq_eq hk2
      refine ⟨r, q, ?_, ?_⟩
      · rw [ha', hr]
        push_cast
        ring
      · have : (k : ℚ) = q + q := by exact_mod_cast hq
        linear_combination (hk - this) / 2
  refine ⟨n, m, ?_⟩
  have hPZ : P = n * N := by
    have : (P : ℚ) = (n : ℚ) * N := by rw [hP, hn]
    exact_mod_cast this
  have hQZ : Q = m * N := by
    have : (Q : ℚ) = (m : ℚ) * N := by rw [hQ, hm]
    exact_mod_cast this
  apply (mul_left_inj' hNK).mp
  rw [hγN, hPZ, hQZ]
  push_cast
  ring

end Arithmetic

/-! ### `End(E_i) = ℤ[i]` -/

section Surjective

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) [W.IsShortNF] [W.IsElliptic]
  (ha₆ : W.a₆ = 0) {i : K} (hi : i ^ 2 = -1)

/-- **`c([a + bi]) = a + bi`.** -/
theorem diffConst_gauss (z : GaussianInt) :
    diffConstHom W (W.gaussianIntCMAction ha₆ i hi z) = z.re + z.im * i :=
  diffConst_eq W (pullbackDifferential_gaussianIntCMAction_invariantDifferential W ha₆ hi z)

variable [CharZero K]

/-- **Every endomorphism of `y² = x³ + a₄x` over a field of characteristic `0` containing `i` is
some `[α]`, `α ∈ ℤ[i]`.** -/
theorem gaussCM_surjective : Function.Surjective (W.gaussianIntCMAction ha₆ i hi) := by
  intro f
  have hf := congrArg (diffConstHom W) (Hom.mul_self_eq_polar_smul_sub_degree f)
  have hg := congrArg (diffConstHom W)
    (Hom.mul_self_eq_polar_smul_sub_degree (f + W.gaussianIntCMAction ha₆ i hi Zsqrtd.sqrtd))
  simp only [zsmul_eq_mul, mul_one, map_mul, map_sub, map_add, map_intCast] at hf hg
  rw [diffConst_gauss W ha₆ hi Zsqrtd.sqrtd] at hg
  simp only [Zsqrtd.re_sqrtd, Zsqrtd.im_sqrtd, Int.cast_zero, Int.cast_one, zero_add,
    one_mul] at hg
  obtain ⟨a, b, hab⟩ := exists_gaussInt_of_quadratic hi hf hg
  refine ⟨⟨a, b⟩, diffConstHom_injective W ?_⟩
  rw [diffConst_gauss, hab]

/-- **`ℤ[i] ≅ End(E)`** in characteristic `0`. -/
noncomputable def gaussHomEquiv : GaussianInt ≃+* Hom W W :=
  RingEquiv.ofBijective (W.gaussianIntCMAction ha₆ i hi)
    ⟨(W.gaussianIntCMAction ha₆ i hi).injective, gaussCM_surjective W ha₆ hi⟩

theorem gaussHomEquiv_apply (z : GaussianInt) :
    gaussHomEquiv W ha₆ hi z = W.gaussianIntCMAction ha₆ i hi z := rfl

include ha₆ hi in
/-- **`End(E_i)` is free of rank `2` over `ℤ`.** -/
theorem finrank_end_gauss : Module.finrank ℤ (Hom W W) = 2 := by
  rw [← (gaussHomEquiv W ha₆ hi).toAddEquiv.toIntLinearEquiv.finrank_eq]
  exact S75.finrank_gaussianInt

end Surjective

/-! ### `Hom(E_i, E_ρ) = 0` -/

section Vanishing

variable {K : Type*} [Field K] [CharZero K]

/-- **`i·D = a + bζ` has no solution with `D ≠ 0`.** -/
theorem eq_zero_of_I_mul_eq {i ζ : K} (hi : i ^ 2 = -1) (hζ : ζ ^ 2 + ζ + 1 = 0) {D a b : ℤ}
    (h : i * D = a + b * ζ) : D = 0 := by
  have hK : ((a ^ 2 - b ^ 2 + D ^ 2 : ℤ) : K) + ((2 * a * b - b ^ 2 : ℤ) : K) * ζ = 0 := by
    push_cast
    linear_combination (-(i * D) - (a + b * ζ)) * h + (D : K) ^ 2 * hi - (b : K) ^ 2 * hζ
  obtain ⟨h0, h1⟩ := int_eq_zero_of_add_mul_eq_zero hζ hK
  have hb : b * (2 * a - b) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp hb with hb | hb
  · subst hb
    nlinarith [sq_nonneg a, sq_nonneg D]
  · have hb' : b = 2 * a := by linear_combination -hb
    subst hb'
    have h3 : D ^ 2 = 3 * a ^ 2 := by linear_combination h0
    have ha := Zeta12.eq_zero_of_sq_eq_three_mul_sq h3
    subst ha
    nlinarith [sq_nonneg D]

/-- **No nonzero morphism from `y² = x³ + a₄x` to `y² + a₃y = x³ + a₆`** over a field of
characteristic `0` containing `i` and `ζ₃`. -/
theorem hom_eq_zero_of_gauss_eis (W₁ : WeierstrassCurve.Affine K) [W₁.IsShortNF] [W₁.IsElliptic]
    (ha₆ : W₁.a₆ = 0) {i : K} (hi : i ^ 2 = -1) (W₂ : WeierstrassCurve K) [IsJZeroNF W₂]
    [W₂.IsElliptic] {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) (f : Hom W₁ W₂.toAffine) : f = 0 := by
  set g : Hom W₂.toAffine W₂.toAffine :=
    (f.comp (W₁.gaussianIntCMAction ha₆ i hi Zsqrtd.sqrtd)).comp f.dual
  obtain ⟨⟨a, b⟩, hab⟩ := eisHom_surjective W₂ hζ g
  have hc := congrArg (diffConstHom W₂.toAffine) hab
  rw [diffConst_eisHom, ← diffConst₂_self, diffConst₂_comp, diffConst₂_comp, diffConst₂_self,
    diffConst_gauss W₁ ha₆ hi Zsqrtd.sqrtd] at hc
  simp only [Zsqrtd.re_sqrtd, Zsqrtd.im_sqrtd, Int.cast_zero, Int.cast_one, zero_add,
    one_mul] at hc
  have hdeg := diffConst₂_dual_comp_self W₁ W₂.toAffine f
  have hD : i * ((f.degree : ℤ) : K) = a + b * ζ := by
    rw [Int.cast_natCast, ← hdeg]
    linear_combination -hc
  have h0 := eq_zero_of_I_mul_eq hi hζ hD
  exact (Hom.degree_eq_zero_iff f).mp (by exact_mod_cast h0)

end Vanishing

/-! ### The curves `32a` and `27a3` -/

section Curves

open TauTrack.S54

instance isShortNF_curve32 (K : Type*) [Field K] : (curve32 K).IsShortNF := ⟨rfl, rfl, rfl⟩

theorem Δ_curve32 (K : Type*) [Field K] : (curve32 K).Δ = 64 := by
  simp only [curve32, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- **`y² = x³ − x` is elliptic in characteristic `0`**: `Δ = 64`. -/
instance isElliptic_curve32 (K : Type*) [Field K] [CharZero K] : (curve32 K).IsElliptic := by
  rw [isElliptic_iff, Δ_curve32]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- **`Hom(E_i, E_ρ) = 0`** over a field of characteristic `0` containing `i` and `ζ₃`. -/
theorem hom_curve32_curve27_eq_zero_of_roots {L : Type*} [Field L] [CharZero L] {i ζ : L}
    (hi : i ^ 2 = -1) (hζ : ζ ^ 2 + ζ + 1 = 0) (f : Hom (curve32 L).toAffine (curve27 L).toAffine) :
    f = 0 :=
  hom_eq_zero_of_gauss_eis (curve32 L).toAffine rfl hi (curve27 L) hζ f

/-- **`Hom(E_i, E_ρ) = 0` over every field of characteristic `0`**, by base change to the
algebraic closure. -/
theorem hom_curve32_curve27_eq_zero (K : Type*) [Field K] [CharZero K]
    (f : Hom (curve32 K).toAffine (curve27 K).toAffine) : f = 0 := by
  obtain ⟨i, hi⟩ : ∃ i : AlgebraicClosure K, i ^ 2 = -1 := by
    obtain ⟨r, hr⟩ := IsAlgClosed.isSquare (-1 : AlgebraicClosure K)
    exact ⟨r, by rw [hr, sq]⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : AlgebraicClosure K, ζ ^ 2 + ζ + 1 = 0 := by
    obtain ⟨r, hr⟩ := IsAlgClosed.isSquare (-3 : AlgebraicClosure K)
    exact ⟨(-1 + r) / 2, by linear_combination (-1 / 4 : AlgebraicClosure K) * hr⟩
  set ι := algebraMap K (AlgebraicClosure K)
  have : ((curve32 K).toAffine.map ι).IsShortNF :=
    ⟨by simp [curve32], by simp [curve32], by simp [curve32]⟩
  have : IsJZeroNF ((curve27 K).map ι) := ⟨by simp [curve27], by simp [curve27], by simp [curve27]⟩
  have ha : ((curve32 K).toAffine.map ι).a₆ = 0 := by simp [curve32]
  rw [← Hom.map_eq_zero_iff f ι]
  exact hom_eq_zero_of_gauss_eis _ ha hi ((curve27 K).map ι) hζ (f.map ι)

end Curves

end TauTrack.HodgeRho
