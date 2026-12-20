module

public import TauTrack.HeegnerBridge.Trace
public import TauCeti.NumberTheory.ModularForms.Fricke.Conjugation
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Every function on `X₀(N)` is rational in `j` and one separating function

Let `N` be prime and `R` a commutative ring mapping to `ℂ`. For `F`, `s` in the class
`IsGamma0Fn N R` (functions on `X₀(N)` with poles at the cusps and expansions over `R` at both)
there are polynomials `D`, `G₀, …, G_N ∈ R[X]`, depending on `F` and `s` only, with

  `F(τ) · D(j(τ)) = ∑ₐ Gₐ(j(τ)) · s(τ)ᵃ`,   `D(j(τ)) = ∏_{i<k} (s_k(τ) − s_i(τ))²`,

where `s_0, …, s_N` are the values of `s` on the fibre of `X₀(N) → X(1)` above `τ`. The
denominator depends on `j(τ)` alone and is non-zero exactly when `s` separates the fibre. With
`s = j(N·)` this expresses every function of the class through the pair `(j(τ), j(Nτ))`, which is
what the main theorem of complex multiplication controls.

The proof uses the Vandermonde matrix `V = (s_iᵃ)` of the fibre: the entries of `VᵀV` and of
`Vᵀ·(F_i)` are traces, hence polynomials in `j` by `exists_aeval_j_eq_trace`, and
`V · adj(VᵀV) · Vᵀ = (det V)² · 1`. No division, no Newton identities, and no cyclotomic descent
are needed, so the statement holds over every coefficient ring.

## Main results

* `IsGamma0Fn.fricke`: the class is stable under the Fricke involution.
* `isGamma0Fn_j`, `isGamma0Fn_jN`: `j` and `jN N = j(N·)` are in the class over `ℤ`.
* `exists_rational_expression`: the displayed identity, for all points of the fibre.
* `IsGamma0Fn.baseChange`: enlarging the coefficient ring.
-/

@[expose] public section

open Matrix Polynomial UpperHalfPlane Filter CongruenceSubgroup
open TauCeti TauCeti.ModularForm FixedDetMatrices
open scoped MatrixGroups Manifold LaurentSeries

noncomputable section

namespace TauTrack.HeegnerBridge

variable (N : ℕ) [NeZero N]

/-! ## Stability under the Fricke involution -/

theorem fricke_smul (σ : Gamma0 N) (τ : ℍ) :
    fricke N ((σ : SL(2, ℤ)) • τ) = frickeConjSL σ • fricke N τ := by
  change frickeGL ℝ N • (SpecialLinearGroup.mapGL ℝ (σ : SL(2, ℤ)) • τ) =
    SpecialLinearGroup.mapGL ℝ (frickeConjSL σ) • (frickeGL ℝ N • τ)
  rw [← mul_smul, ← mul_smul, frickeGL_mul_mapGL]

theorem fricke_comp_fricke (F : ℍ → ℂ) : (F ∘ fricke N) ∘ fricke N = F := by
  funext τ
  simp only [Function.comp_apply, fricke_fricke]

variable {N}

theorem IsGamma0Fn.fricke {R : Type*} [CommRing R] [Algebra R ℂ] {F : ℍ → ℂ}
    (hF : IsGamma0Fn N R F) : IsGamma0Fn N R (F ∘ HeegnerBridge.fricke N) where
  mdiff := hF.mdiff.comp (mdifferentiable_fricke N)
  inv γ hγ τ := by
    change F (HeegnerBridge.fricke N (γ • τ)) = F (HeegnerBridge.fricke N τ)
    have h := fricke_smul N ⟨γ, hγ⟩ τ
    rw [h, hF.inv _ (frickeConjSL_mem_Gamma0 _)]
  mer := hF.mer_fricke
  coeff := hF.coeff_fricke
  mer_fricke := by rw [fricke_comp_fricke]; exact hF.mer
  coeff_fricke := by rw [fricke_comp_fricke]; exact hF.coeff

theorem coeffSeries_mono {R S : Type*} [CommRing R] [CommRing S] [Algebra R ℂ] [Algebra S ℂ]
    [Algebra R S] [IsScalarTower R S ℂ] : coeffSeries R ≤ coeffSeries S := by
  intro x hx
  rw [mem_coeffSeries] at hx ⊢
  intro n
  obtain ⟨r, hr⟩ := hx n
  exact ⟨algebraMap R S r, by rw [← hr, ← IsScalarTower.algebraMap_apply]⟩

/-- Enlarging the coefficient ring. -/
theorem IsGamma0Fn.baseChange {R : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R ℂ]
    [Algebra S ℂ] [Algebra R S] [IsScalarTower R S ℂ] {F : ℍ → ℂ} (hF : IsGamma0Fn N R F) :
    IsGamma0Fn N S F where
  mdiff := hF.mdiff
  inv := hF.inv
  mer := hF.mer
  coeff := coeffSeries_mono hF.coeff
  mer_fricke := hF.mer_fricke
  coeff_fricke := coeffSeries_mono hF.coeff_fricke

/-! ## The functions `j` and `j(N·)` -/

variable (N)

/-- The function `τ ↦ j(Nτ)`. -/
def jN (τ : ℍ) : ℂ := j (scaleGL N • τ)

/-- The positive real number `N`. -/
def posN : {x : ℝ // 0 < x} := ⟨N, Nat.cast_pos.mpr (NeZero.pos N)⟩

theorem scaleGL_smul_eq (τ : ℍ) : scaleGL N • τ = posN N • τ := by
  apply UpperHalfPlane.ext
  rw [coe_scaleGL_smul, UpperHalfPlane.coe_pos_real_smul]
  simp [posN]

theorem jN_eq (τ : ℍ) : jN N τ = j (posN N • τ) := by
  rw [jN, scaleGL_smul_eq]

theorem j_comp_fricke : j ∘ fricke N = jN N := by
  funext τ
  change j (frickeGL ℝ N • τ) = jN N τ
  rw [frickeGL_smul_eq_S_smul, j_smul_SL2Z, jN_eq]
  rfl

theorem jN_comp_fricke : jN N ∘ fricke N = j := by
  rw [← j_comp_fricke, fricke_comp_fricke]

theorem mdifferentiable_jN : MDiff (jN N) := by
  rw [← j_comp_fricke]
  exact j_mdifferentiable.comp (mdifferentiable_fricke N)

theorem laurentQExpansion_j_mem : TauCeti.UpperHalfPlane.laurentQExpansion 1 j ∈ coeffSeries ℤ :=
  mem_coeffSeries.mpr fun n ↦ by
    obtain ⟨m, hm⟩ := exists_laurentQExpansion_j_coeff_eq_intCast n
    exact ⟨m, by rw [hm]; rfl⟩

private theorem jN_data :
    MeromorphicAt (cuspFunction 1 (jN N)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (jN N) =
        LaurentSeries.expand ℂ ⟨N, NeZero.pos N⟩ (TauCeti.UpperHalfPlane.laurentQExpansion 1 j) := by
  have hfun : jN N = fun τ ↦ j (posN N • τ) := funext (jN_eq N)
  have hper : Function.Periodic ((fun τ ↦ j (posN N • τ)) ∘ ofComplex)
      (((1 : ℝ) / (posN N : ℝ) : ℝ) : ℂ) :=
    TauCeti.UpperHalfPlane.periodic_pos_real_smul_comp_ofComplex
      (h := 1) (by simpa using periodic_j_comp_ofComplex) (posN N)
  have hmer : MeromorphicAt (cuspFunction ((1 : ℝ) / (posN N : ℝ)) fun τ ↦ j (posN N • τ)) 0 :=
    TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pos_real_smul one_pos (posN N)
      meromorphicAt_cuspFunction_j
  have hpos : (0 : ℝ) < (1 : ℝ) / (posN N : ℝ) := div_pos one_pos (posN N).property
  have hone : (((⟨N, NeZero.pos N⟩ : ℕ+) : ℕ) : ℝ) * ((1 : ℝ) / (posN N : ℝ)) = 1 := by
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    simp [posN, hN]
  have h1' := TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pnat_mul hpos hper hmer
    ⟨N, NeZero.pos N⟩
  have h2' := TauCeti.UpperHalfPlane.laurentQExpansion_pnat_mul hper hmer ⟨N, NeZero.pos N⟩
  have h1 : MeromorphicAt (cuspFunction 1 fun τ ↦ j (posN N • τ)) 0 := by
    convert h1' using 2
    exact hone.symm
  have h2 : TauCeti.UpperHalfPlane.laurentQExpansion 1 (fun τ ↦ j (posN N • τ)) =
      LaurentSeries.expand ℂ ⟨N, NeZero.pos N⟩ (TauCeti.UpperHalfPlane.laurentQExpansion
        ((1 : ℝ) / (posN N : ℝ)) fun τ ↦ j (posN N • τ)) := by
    rw [← h2']
    congr 1
    exact hone.symm
  rw [hfun]
  refine ⟨h1, ?_⟩
  rw [h2, TauCeti.UpperHalfPlane.laurentQExpansion_pos_real_smul one_pos (posN N)
    meromorphicAt_cuspFunction_j]

theorem meromorphicAt_cuspFunction_jN : MeromorphicAt (cuspFunction 1 (jN N)) 0 :=
  (jN_data N).1

/-- The `q`-expansion of `j(N·)` is that of `j` in the variable `qᴺ`. -/
theorem laurentQExpansion_jN :
    TauCeti.UpperHalfPlane.laurentQExpansion 1 (jN N) =
      LaurentSeries.expand ℂ ⟨N, NeZero.pos N⟩ (TauCeti.UpperHalfPlane.laurentQExpansion 1 j) :=
  (jN_data N).2

theorem laurentQExpansion_jN_mem :
    TauCeti.UpperHalfPlane.laurentQExpansion 1 (jN N) ∈ coeffSeries ℤ := by
  rw [laurentQExpansion_jN]
  obtain ⟨J, hJ⟩ := laurentQExpansion_j_mem
  refine ⟨LaurentSeries.expand ℤ ⟨N, NeZero.pos N⟩ J, ?_⟩
  rw [← hJ]
  exact LaurentSeries.mapRingHom_expand _ _ _

/-- The invariant `j` is a function on `X₀(N)` with integral expansions at both cusps. -/
theorem isGamma0Fn_j : IsGamma0Fn N ℤ j where
  mdiff := j_mdifferentiable
  inv γ _ τ := j_smul_SL2Z γ τ
  mer := meromorphicAt_cuspFunction_j
  coeff := laurentQExpansion_j_mem
  mer_fricke := by rw [j_comp_fricke]; exact meromorphicAt_cuspFunction_jN N
  coeff_fricke := by rw [j_comp_fricke]; exact laurentQExpansion_jN_mem N

/-- The function `j(N·)` is a function on `X₀(N)` with integral expansions at both cusps. -/
theorem isGamma0Fn_jN : IsGamma0Fn N ℤ (jN N) := by
  rw [← j_comp_fricke]
  exact (isGamma0Fn_j N).fricke

/-! ## The fibre is multiplicative -/

theorem orbitVal_mul (F G : ℍ → ℂ) (τ : ℍ) (i : Fin (N + 1)) :
    orbitVal N (F * G) τ i = orbitVal N F τ i * orbitVal N G τ i := by
  refine Fin.cases ?_ (fun b ↦ ?_) i <;> simp

theorem orbitVal_pow (F : ℍ → ℂ) (n : ℕ) (τ : ℍ) (i : Fin (N + 1)) :
    orbitVal N (F ^ n) τ i = orbitVal N F τ i ^ n := by
  refine Fin.cases ?_ (fun b ↦ ?_) i <;> simp

/-! ## The rational expression -/

variable {N}

/-- **Every function on `X₀(N)` is rational in `j` and a second function `s`, with a denominator
in `j` alone.** For `F`, `s` in the class over `R` there are `D`, `G₀, …, G_N ∈ R[X]` such that,
at every `τ` and every point `i` of the fibre above `j(τ)`,

  `F_i · D(j) = ∑ₐ Gₐ(j) · s_iᵃ`,  with `D(j) = det(s_kᵃ)² = ∏_{i<k} (s_k − s_i)²`. -/
theorem exists_rational_expression {R : Type*} [CommRing R] [Algebra R ℂ] {F s : ℍ → ℂ}
    (hN : N.Prime) (hF : IsGamma0Fn N R F) (hs : IsGamma0Fn N R s) :
    ∃ (D : R[X]) (G : Fin (N + 1) → R[X]), ∀ τ : ℍ,
      aeval (j τ) D = (Matrix.vandermonde (orbitVal N s τ)).det ^ 2 ∧
      ∀ i, orbitVal N F τ i * aeval (j τ) D =
        ∑ a : Fin (N + 1), aeval (j τ) (G a) * orbitVal N s τ i ^ (a : ℕ) := by
  classical
  -- the traces of the powers of `s` and of `F · sᵃ`
  choose P hP using fun k : ℕ ↦ exists_aeval_j_eq_trace hN (hs.pow k)
  choose Q hQ using fun a : ℕ ↦ exists_aeval_j_eq_trace hN (hF.mul (hs.pow a))
  let Mp : Matrix (Fin (N + 1)) (Fin (N + 1)) R[X] := Matrix.of fun a b ↦ P ((a : ℕ) + (b : ℕ))
  let Qv : Fin (N + 1) → R[X] := fun a ↦ Q (a : ℕ)
  refine ⟨Mp.det, Mp.adjugate *ᵥ Qv, fun τ ↦ ?_⟩
  set φ : R[X] →+* ℂ := (aeval (j τ) : R[X] →ₐ[R] ℂ).toRingHom with hφ
  set u := orbitVal N s τ with hu
  set f := orbitVal N F τ with hf
  set V := Matrix.vandermonde u with hV
  have hMV : φ.mapMatrix Mp = Vᵀ * V := by
    ext a b
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply]
    change aeval (j τ) (P ((a : ℕ) + (b : ℕ))) = _
    rw [hP, trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [orbitVal_pow, Matrix.transpose_apply, hV, Matrix.vandermonde_apply,
      Matrix.vandermonde_apply, pow_add]
  have hQV : (fun a ↦ φ (Qv a)) = Vᵀ *ᵥ f := by
    funext a
    change aeval (j τ) (Q (a : ℕ)) = _
    rw [hQ, trace, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [orbitVal_mul, orbitVal_pow, Matrix.transpose_apply, hV, Matrix.vandermonde_apply,
      mul_comm]
  have hdet : aeval (j τ) Mp.det = V.det ^ 2 := by
    change φ Mp.det = _
    rw [RingHom.map_det, hMV, Matrix.det_mul, Matrix.det_transpose, sq]
  refine ⟨hdet, fun i ↦ ?_⟩
  -- `V · adj(VᵀV) · Vᵀ = (det V)² · 1`
  have hkey : V * (Vᵀ * V).adjugate * Vᵀ = (V.det ^ 2) • (1 : Matrix _ _ ℂ) := by
    rw [Matrix.adjugate_mul_distrib, ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_assoc,
      Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, ← sq]
  have hadj : (fun a ↦ φ ((Mp.adjugate *ᵥ Qv) a)) = (Vᵀ * V).adjugate *ᵥ (Vᵀ *ᵥ f) := by
    funext a
    rw [← hQV, ← hMV, ← RingHom.map_adjugate, Matrix.mulVec, dotProduct, map_sum, Matrix.mulVec,
      dotProduct]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_mul]
    rfl
  have hrow : (V *ᵥ ((Vᵀ * V).adjugate *ᵥ (Vᵀ *ᵥ f))) i = V.det ^ 2 * f i := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hkey, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    rfl
  rw [hdet, mul_comm, ← hrow, ← hadj, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hV, Matrix.vandermonde_apply, mul_comm]
  rfl

/-- The denominator of `exists_rational_expression` does not vanish at `τ` exactly when `s`
separates the fibre above `j(τ)`. -/
theorem vandermonde_orbitVal_det_ne_zero_iff (s : ℍ → ℂ) (τ : ℍ) :
    (Matrix.vandermonde (orbitVal N s τ)).det ^ 2 ≠ 0 ↔ Function.Injective (orbitVal N s τ) := by
  rw [pow_ne_zero_iff two_ne_zero, Matrix.det_vandermonde_ne_zero_iff]

end TauTrack.HeegnerBridge
