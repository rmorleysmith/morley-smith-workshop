import TauTrack.HodgeRho.EisensteinHom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree

/-!
# `End(E) = ℤ[ρ]` for `y² + a₃y = x³ + a₆` in characteristic `0`

`EisensteinHom.lean` built the faithful action `eisCM W hζ : CMAction EisInt W` of `ℤ[ρ]` on
`E : y² + a₃y = x³ + a₆` over a field `K` containing a root `ζ` of `X² + X + 1`. Here it is shown
to be **onto** when `K` has characteristic `0`: every endomorphism of `E` over `K` is some `[α]`.

## The differential constant

* `diffConst`: **`f^*ω = c(f)·ω`** for the invariant differential `ω` (TauCeti's
  `Hom.existsUnique_pullbackDifferential_invariantDifferential_eq_smul`).
* `diffConstHom`: **`c : End(E) → K` is a ring homomorphism** (`c(f + g) = c(f) + c(g)` is TauCeti's
  `pullbackDifferential_add_invariantDifferential`, `c(f ∘ g) = c(f)c(g)` is functoriality), and
  `diffConstHom_injective`: **in characteristic `0` it is injective** (a nonzero isogeny is
  separable, so it pulls `ω` back to a nonzero multiple).
* `diffConst_rhoHom`: **`c([ρ]) = ζ`** (`rhoChange` has `u = ζ`), so `c([a + bω]) = a + bζ`.

## The argument

Every `f` satisfies `f² = t f − d` with `t, d ∈ ℤ` (TauCeti's `mul_self_eq_polar_smul_sub_degree`),
and so does `f + [ρ]`, with `t′, d′`. Applying `c`, `γ = c(f)` satisfies `γ² = tγ − d` and
`(γ + ζ)² = t′(γ + ζ) − d′`; subtracting, `γ(w + 2ζ) = uζ + v` with integers `w, u, v`, and
multiplying by the conjugate `w − 2 − 2ζ`, **`Nγ = P + Qζ` with `N = (w − 1)² + 3 > 0`**
(`exists_eisInt_of_quadratic`). Substituting in `γ² = tγ − d` and comparing the coefficients of
`1, ζ` (independent over `ℤ`: `A + Bζ = 0` forces `A² − AB + B² = 0`) gives, for `a = P/N`,
`b = Q/N`: `b(2a − b − t) = 0` and `a² − ta + (d − b²) = 0`. Either `b = 0`, or `3b² = 4d − t²`, so
`3b` is integral over `ℤ`, hence an integer `k` with `3 ∣ k²`; either way `b ∈ ℤ`, and then `a`
is integral over `ℤ`. So `γ = a + bζ = c([a + bω])` and `f = [a + bω]` by injectivity of `c`.

* **`eisHom_surjective`, `eisCM_surjective`: `ℤ[ρ] → End(E)` is onto**, and `eisHomEquiv` is the
  ring isomorphism **`ℤ[ρ] ≅ End(E)`**; `finrank_end`: `End(E)` is free of rank `2` over `ℤ`.

This is the missing input of TauCeti's `CMAction.surjective_of_finrank_le` (whose
`Module.Finite ℤ (Hom W W)` TauCeti has only for ordinary curves over finite fields) for these
curves in characteristic `0`.

Classical: Silverman, *AEC* III.5 (invariant differential), III.9.4–III.10.1 (`End(E)` for
`j = 0`); Deuring (1941). The route through the differential constant is the proof of
*AEC* VI.5.5 (`End(E) → ℂ` is injective) read algebraically.
-/

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine QuadraticAlgebra Polynomial

namespace TauTrack.HodgeRho

/-! ### The differential constant -/

section Constant

variable {K : Type*} [Field K] (V : WeierstrassCurve.Affine K) [V.IsElliptic]

/-- **The differential constant**: `f^*ω = c(f)·ω`. -/
noncomputable def diffConst (f : Hom V V) : K :=
  (Hom.existsUnique_pullbackDifferential_invariantDifferential_eq_smul f).exists.choose

theorem diffConst_spec (f : Hom V V) :
    f.pullbackDifferential (invariantDifferential V) = diffConst V f • invariantDifferential V :=
  (Hom.existsUnique_pullbackDifferential_invariantDifferential_eq_smul f).exists.choose_spec

theorem diffConst_eq {f : Hom V V} {c : K}
    (h : f.pullbackDifferential (invariantDifferential V) = c • invariantDifferential V) :
    diffConst V f = c :=
  (Hom.existsUnique_pullbackDifferential_invariantDifferential_eq_smul f).unique
    (diffConst_spec V f) h

/-- **`c : End(E) → K` is a ring homomorphism.** -/
noncomputable def diffConstHom : Hom V V →+* K where
  toFun := diffConst V
  map_one' := diffConst_eq V (by rw [Hom.one_def, Hom.pullbackDifferential_id, LinearMap.id_apply,
    one_smul])
  map_mul' f g := diffConst_eq V (by
    rw [Hom.mul_def, Hom.pullbackDifferential_comp, LinearMap.comp_apply, diffConst_spec V f,
      LinearMap.map_smul, diffConst_spec V g, smul_smul])
  map_zero' := diffConst_eq V (by rw [Hom.pullbackDifferential_zero, LinearMap.zero_apply,
    zero_smul])
  map_add' f g := diffConst_eq V (by
    rw [Hom.pullbackDifferential_add_invariantDifferential, diffConst_spec, diffConst_spec,
      add_smul])

theorem diffConstHom_apply (f : Hom V V) : diffConstHom V f = diffConst V f := rfl

/-- **In characteristic `0` the differential constant is injective**: a nonzero endomorphism is a
separable isogeny, which pulls `ω` back to a nonzero multiple. -/
theorem diffConstHom_injective [CharZero K] : Function.Injective (diffConstHom V) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  obtain ⟨φ, rfl⟩ := (Hom.eq_zero_or_exists_ofIsogeny f).resolve_left hne
  have h := diffConst_spec V (Hom.ofIsogeny φ)
  rw [Hom.pullbackDifferential_ofIsogeny] at h
  exact Isogeny.ne_zero_of_pullbackDifferential_eq_smul φ h hf

end Constant

/-! ### The arithmetic -/

section Arithmetic

variable {K : Type*} [Field K] [CharZero K] {ζ : K}

/-- **`1, ζ` are independent over `ℤ`**: `A + Bζ = 0` gives `A² − AB + B² = 0`. -/
theorem int_eq_zero_of_add_mul_eq_zero (hζ : ζ ^ 2 + ζ + 1 = 0) {A B : ℤ}
    (h : (A : K) + B * ζ = 0) : A = 0 ∧ B = 0 := by
  have hK : ((A ^ 2 - A * B + B ^ 2 : ℤ) : K) = 0 := by
    push_cast
    linear_combination (A - B - B * ζ) * h + (B : K) ^ 2 * hζ
  have hZ : A ^ 2 - A * B + B ^ 2 = 0 := by exact_mod_cast hK
  constructor
  · nlinarith [sq_nonneg (A - 2 * B), sq_nonneg A]
  · nlinarith [sq_nonneg (2 * A - B), sq_nonneg B]

/-- A rational root of a monic integer quadratic is an integer. -/
theorem exists_int_of_monic_quadratic {x : ℚ} {s e : ℤ} (h : x ^ 2 - s * x + e = 0) :
    ∃ n : ℤ, (n : ℚ) = x := by
  have hint : IsIntegral ℤ x := by
    refine ⟨X ^ 2 - Polynomial.C s * X + Polynomial.C e, by monicity!, ?_⟩
    rw [← Polynomial.aeval_def]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_intCast, eq_intCast]
    exact h
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  exact ⟨n, by rw [← hn, eq_intCast]⟩

/-- **An element with two integral quadratic relations, for `γ` and `γ + ζ`, lies in `ℤ[ζ]`.** -/
theorem exists_eisInt_of_quadratic (hζ : ζ ^ 2 + ζ + 1 = 0) {γ : K} {t d t' d' : ℤ}
    (h1 : γ * γ = t * γ - d) (h2 : (γ + ζ) * (γ + ζ) = t' * (γ + ζ) - d') :
    ∃ a b : ℤ, γ = a + b * ζ := by
  set w : ℤ := t - t'
  set u : ℤ := t' + 1
  set v : ℤ := d + 1 - d'
  set N : ℤ := w ^ 2 - 2 * w + 4 with hNdef
  set Q : ℤ := u * w - 2 * v
  set P : ℤ := 2 * u + v * w - 2 * v
  have hN : 0 < N := by nlinarith [sq_nonneg (w - 1)]
  have hNK : (N : K) ≠ 0 := by exact_mod_cast hN.ne'
  -- `Nγ = P + Qζ`
  have hγN : γ * N = P + Q * ζ := by
    simp only [hNdef, w, u, v, P, Q]
    push_cast
    linear_combination ((t : K) - t' - 2 - 2 * ζ) * (h2 - h1) + (4 * γ - 2 * (t' + 1) -
      ((t : K) - t' - 2 - 2 * ζ)) * hζ
  -- the coefficients of `1` and `ζ`
  set A : ℤ := P ^ 2 - Q ^ 2 - t * N * P + d * N ^ 2
  set B : ℤ := 2 * P * Q - Q ^ 2 - t * N * Q
  have hAB : (A : K) + B * ζ = 0 := by
    simp only [A, B]
    push_cast
    linear_combination (N : K) ^ 2 * h1 - (γ * N + P + Q * ζ - t * N) * hγN - (Q : K) ^ 2 * hζ
  obtain ⟨hA, hB⟩ := int_eq_zero_of_add_mul_eq_zero hζ hAB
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
  have hBq : b * (2 * a - b - t) = 0 := by
    have : ((B : ℤ) : ℚ) = 0 := by exact_mod_cast hB
    simp only [B] at this
    push_cast at this
    rw [hP, hQ] at this
    apply (mul_left_inj' hN2).mp
    linear_combination this
  -- `b` is an integer
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ℚ) = b := by
    rcases mul_eq_zero.mp hBq with h0 | h0
    · exact ⟨0, by rw [h0, Int.cast_zero]⟩
    · have ha' : a = (b + t) / 2 := by linear_combination h0 / 2
      rw [ha'] at hAq
      have h3 : (3 * b) ^ 2 - ((0 : ℤ) : ℚ) * (3 * b) +
          ((-(3 * (4 * d - t ^ 2)) : ℤ) : ℚ) = 0 := by
        push_cast
        linear_combination (-12 : ℚ) * hAq
      obtain ⟨k, hk⟩ := exists_int_of_monic_quadratic h3
      have hk2 : k ^ 2 = 3 * (4 * d - t ^ 2) := by
        have : (k : ℚ) ^ 2 = 3 * (4 * d - t ^ 2) := by
          rw [hk]
          linear_combination (-12 : ℚ) * hAq
        exact_mod_cast this
      have h3k : (3 : ℤ) ∣ k := Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨_, hk2⟩
      obtain ⟨m, rfl⟩ := h3k
      exact ⟨m, by push_cast at hk; linarith⟩
  -- then `a` is an integer
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℚ) = a := by
    refine exists_int_of_monic_quadratic (s := t) (e := d - m ^ 2) ?_
    push_cast
    rw [hm]
    linear_combination hAq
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

/-! ### `End(E) = ℤ[ρ]` -/

section Surjective

variable {K : Type*} [Field K] (W : WeierstrassCurve K) [IsJZeroNF W] [W.IsElliptic] {ζ : K}
  (hζ : ζ ^ 2 + ζ + 1 = 0)

/-- **`c([ρ]) = ζ`**: `[ρ]` is the change of variables with `u = ζ`. -/
theorem diffConst_rhoHom : diffConst W.toAffine (rhoHom W hζ) = ζ :=
  diffConst_eq _ (by
    rw [rhoHom, Hom.pullbackDifferential_ofIsogeny, rhoIsogeny,
      pullbackDifferential_variableChangeIsogeny_invariantDifferential]
    rfl)

/-- **`c([a + bω]) = a + bζ`.** -/
theorem diffConst_eisHom (α : EisInt) :
    diffConstHom W.toAffine (eisHom W hζ α) = α.re + α.im * ζ := by
  rw [eisHom_apply, map_add, map_zsmul, map_zsmul, map_one, diffConstHom_apply, diffConst_rhoHom,
    zsmul_eq_mul, zsmul_eq_mul, mul_one]

variable [CharZero K]

/-- **Every endomorphism of `y² + a₃y = x³ + a₆` over a field of characteristic `0` containing
`ζ` is some `[α]`, `α ∈ ℤ[ρ]`.** -/
theorem eisHom_surjective : Function.Surjective (eisHom W hζ) := by
  intro f
  set c := diffConstHom W.toAffine
  have hf := congrArg c (Hom.mul_self_eq_polar_smul_sub_degree f)
  have hg := congrArg c (Hom.mul_self_eq_polar_smul_sub_degree (f + rhoHom W hζ))
  simp only [zsmul_eq_mul, mul_one, map_mul, map_sub, map_add, map_intCast] at hf hg
  rw [diffConstHom_apply W.toAffine (rhoHom W hζ), diffConst_rhoHom] at hg
  obtain ⟨a, b, hab⟩ := exists_eisInt_of_quadratic hζ hf hg
  refine ⟨⟨a, b⟩, diffConstHom_injective W.toAffine ?_⟩
  rw [diffConst_eisHom, hab]

/-- **`eisCM` is onto.** -/
theorem eisCM_surjective : Function.Surjective (eisCM W hζ) := fun f ↦ by
  obtain ⟨α, hα⟩ := eisHom_surjective W hζ f
  exact ⟨α, by rw [eisCM_apply, hα]⟩

/-- **`ℤ[ρ] ≅ End(E)`** in characteristic `0`. -/
noncomputable def eisHomEquiv : EisInt ≃+* Hom W.toAffine W.toAffine :=
  RingEquiv.ofBijective (eisHom W hζ) ⟨eisHom_injective W hζ, eisHom_surjective W hζ⟩

theorem eisHomEquiv_apply (α : EisInt) : eisHomEquiv W hζ α = eisHom W hζ α := rfl

include hζ in
/-- **`End(E)` is free of rank `2` over `ℤ`.** -/
theorem finrank_end : Module.finrank ℤ (Hom W.toAffine W.toAffine) = 2 := by
  rw [← (eisHomEquiv W hζ).toAddEquiv.toIntLinearEquiv.finrank_eq, QuadraticAlgebra.finrank_eq_two]

include hζ in
theorem moduleFinite_end : Module.Finite ℤ (Hom W.toAffine W.toAffine) :=
  Module.Finite.equiv (eisHomEquiv W hζ).toAddEquiv.toIntLinearEquiv

end Surjective

end TauTrack.HodgeRho
