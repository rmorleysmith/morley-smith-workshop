module

public import TauTrack.Heegner.ModularPolynomialKronecker
public import TauTrack.Heegner.CMPoints
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.ModularForms.QExpansion.Affine

/-!
# Modular functions on `Γ₀(N)` with coefficients in a ring, and their trace to level one

Let `N` be a prime and `R` a commutative ring with a map to `ℂ`. A function `F : ℍ → ℂ` is in
the class `IsGamma0Fn N R` when it is holomorphic on `ℍ`, invariant under `Γ₀(N)`, and both `F`
and its Fricke transform `F ∘ w_N` (`w_N τ = −1/(Nτ)`) are meromorphic at `i∞` with Laurent
`q`-coefficients in the image of `R`. These are the functions on `X₀(N)` with poles only at the
two cusps and expansions over `R` at both.

The class is closed under sums, products and the Fricke involution, and contains the constants
of `R`, the invariant `j` and `j(N·)`.

## Main results

* `IsGamma0Fn`: the class; `add`, `mul`, `pow`, `const`, `fricke`, `sum`.
* `isGamma0Fn_j`, `isGamma0Fn_jN`: `j` and `τ ↦ j(Nτ)` over `ℤ`.
* `orbitVal N F τ : Fin (N + 1) → ℂ`: the values of `F` on the fibre of `X₀(N) → X(1)` above
  `τ`, namely `F(τ)` and `F(−1/(τ + b))`, `b < N`.
* `trace N F τ`: the sum of the fibre, and `trace_smul`: it is invariant under `SL₂(ℤ)`.
* `exists_aeval_j_eq_trace`: **the trace of a function of the class over `R` is a polynomial in
  `j` with coefficients in `R`.** No division occurs: the `q`-expansion of the trace is
  `∑ₙ (aₙ + N·b_{Nn}) qⁿ` for `F = ∑ aₙqⁿ`, `F ∘ w_N = ∑ bₙqⁿ`.

Classical source: the trace from `Γ₀(N)` to `SL₂(ℤ)` and the level-one `q`-expansion principle
(Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, §6.9; recalled).
-/

@[expose] public section

open Matrix Polynomial UpperHalfPlane Filter CongruenceSubgroup
open TauCeti TauCeti.ModularForm FixedDetMatrices
open scoped MatrixGroups Manifold LaurentSeries

local notation "𝕢" => Function.Periodic.qParam

noncomputable section

namespace TauTrack.HeegnerBridge

variable (N : ℕ) [NeZero N]

/-! ## The Fricke involution and the fibre above a point of the `j`-line -/

/-- The Fricke involution `w_N τ = −1/(Nτ)` on the upper half-plane. -/
def fricke (τ : ℍ) : ℍ := frickeGL ℝ N • τ

theorem coe_fricke (τ : ℍ) : ((fricke N τ : ℍ) : ℂ) = -1 / (N * τ) :=
  TauTrack.Heegner.coe_frickeGL_smul τ

theorem fricke_fricke (τ : ℍ) : fricke N (fricke N τ) = τ := by
  apply UpperHalfPlane.ext
  rw [coe_fricke, coe_fricke]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  field_simp

theorem mdifferentiable_fricke : MDiff (fricke N) := by
  refine mdifferentiable_smul ?_
  rw [val_det_frickeGL]
  exact_mod_cast NeZero.pos N

/-- The matrix `(1 b; 0 N)` of determinant `N`. -/
def shiftMat (b : Fin N) : FixedDetMatrix (Fin 2) ℤ (N : ℤ) :=
  ⟨!![1, (b : ℤ); 0, (N : ℤ)], by simp⟩

omit [NeZero N] in
theorem shiftMat_mem_reps (b : Fin N) : shiftMat N b ∈ reps (N : ℤ) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change (0 : ℤ) < 1
    norm_num
  · change (0 : ℤ) ≤ (b : ℤ)
    exact Int.natCast_nonneg _
  · change |(b : ℤ)| < |(N : ℤ)|
    rw [Int.abs_natCast, Int.abs_natCast]
    exact_mod_cast b.isLt

theorem natCast_int_ne_zero : ((N : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)

/-- The map `τ ↦ (τ + b)/N` on the upper half-plane. -/
def shift (b : Fin N) (τ : ℍ) : ℍ := toGLReal (natCast_int_ne_zero N) (shiftMat N b) • τ

theorem coe_shift (b : Fin N) (τ : ℍ) : ((shift N b τ : ℍ) : ℂ) = ((τ : ℂ) + b) / N := by
  have hdet : 0 < ((toGLReal (natCast_int_ne_zero N) (shiftMat N b)).det : ℝ) := by
    rw [det_toGLReal]
    exact_mod_cast NeZero.pos N
  rw [shift, UpperHalfPlane.coe_smul_of_det_pos hdet]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal_apply]
  simp [shiftMat]

theorem mdifferentiable_shift (b : Fin N) : MDiff (shift N b) := by
  refine mdifferentiable_smul ?_
  rw [det_toGLReal]
  exact_mod_cast NeZero.pos N

/-- The coset representative `S·Tᵇ = (0 −1; 1 b)` of `Γ₀(N)` in `SL₂(ℤ)`. -/
def repMat (b : ℤ) : SL(2, ℤ) := ⟨!![0, -1; 1, b], by simp⟩

theorem coe_repMat (b : ℤ) : (repMat b : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, b] := rfl

theorem coe_repMat_smul (b : ℤ) (τ : ℍ) : ((repMat b • τ : ℍ) : ℂ) = -1 / ((τ : ℂ) + b) := by
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp [repMat]

theorem fricke_shift (b : Fin N) (τ : ℍ) :
    fricke N (shift N b τ) = repMat (b : ℤ) • τ := by
  apply UpperHalfPlane.ext
  rw [coe_fricke, coe_shift, coe_repMat_smul]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hτ : (τ : ℂ) + (b : ℕ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.natCast_im, add_zero, Complex.zero_im] at him
    exact τ.im_ne_zero him
  push_cast
  field_simp

/-- The values of `F` on the fibre of `X₀(N) → X(1)` above `τ`: `F(τ)`, then `F(−1/(τ + b))`
for `b < N`. -/
def orbitVal (F : ℍ → ℂ) (τ : ℍ) : Fin (N + 1) → ℂ :=
  Fin.cons (F τ) fun b ↦ F (fricke N (shift N b τ))

@[simp] theorem orbitVal_zero (F : ℍ → ℂ) (τ : ℍ) : orbitVal N F τ 0 = F τ := rfl

@[simp] theorem orbitVal_succ (F : ℍ → ℂ) (τ : ℍ) (b : Fin N) :
    orbitVal N F τ b.succ = F (fricke N (shift N b τ)) := by
  simp [orbitVal]

/-- The trace of `F` from `Γ₀(N)` to `SL₂(ℤ)`: the sum of `F` over the fibre above `τ`. -/
def trace (F : ℍ → ℂ) (τ : ℍ) : ℂ := ∑ i, orbitVal N F τ i

theorem trace_eq (F : ℍ → ℂ) (τ : ℍ) :
    trace N F τ = F τ + ∑ b : Fin N, F (fricke N (shift N b τ)) := by
  simp [trace, Fin.sum_univ_succ]

/-! ## Invariance of the trace -/

section Invariance

variable {N}

/-- The cosets of `Γ₀(N)` form a finite type. -/
local instance : Fintype (SL(2, ℤ) ⧸ Gamma0 N) := Subgroup.fintypeQuotientOfFiniteIndex

/-- The value of a `Γ₀(N)`-invariant function at `g⁻¹τ`, as a function of the left coset
`gΓ₀(N)`. -/
def cosetVal {F : ℍ → ℂ} (hF : ∀ γ ∈ Gamma0 N, ∀ τ, F (γ • τ) = F τ) (τ : ℍ) :
    SL(2, ℤ) ⧸ Gamma0 N → ℂ :=
  Quotient.lift (fun g : SL(2, ℤ) ↦ F (g⁻¹ • τ)) (by
    intro a b hab
    have h : a⁻¹ * b ∈ Gamma0 N := QuotientGroup.leftRel_apply.mp hab
    change F (a⁻¹ • τ) = F (b⁻¹ • τ)
    have h2 : a⁻¹ • τ = (a⁻¹ * b) • (b⁻¹ • τ) := by
      rw [← mul_smul, mul_assoc, mul_inv_cancel, mul_one]
    rw [h2, hF _ h])

omit [NeZero N] in
theorem cosetVal_mk {F : ℍ → ℂ} (hF : ∀ γ ∈ Gamma0 N, ∀ τ, F (γ • τ) = F τ) (τ : ℍ)
    (g : SL(2, ℤ)) : cosetVal hF τ (g : SL(2, ℤ) ⧸ Gamma0 N) = F (g⁻¹ • τ) := rfl

omit [NeZero N] in
theorem cosetVal_smul {F : ℍ → ℂ} (hF : ∀ γ ∈ Gamma0 N, ∀ τ, F (γ • τ) = F τ) (τ : ℍ)
    (γ : SL(2, ℤ)) (q : SL(2, ℤ) ⧸ Gamma0 N) :
    cosetVal hF (γ • τ) q = cosetVal hF τ (γ⁻¹ • q) := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    rw [cosetVal_mk, MulAction.Quotient.smul_mk, cosetVal_mk, smul_eq_mul, _root_.mul_inv_rev,
      inv_inv, mul_smul]

/-- The coset of `Γ₀(N)` attached to an index of the fibre. -/
def cosetOf (N : ℕ) : Fin (N + 1) → SL(2, ℤ) ⧸ Gamma0 N :=
  Fin.cons ((1 : SL(2, ℤ)) : SL(2, ℤ) ⧸ Gamma0 N)
    fun b ↦ (((repMat (b : ℤ))⁻¹ : SL(2, ℤ)) : SL(2, ℤ) ⧸ Gamma0 N)

theorem cosetVal_cosetOf {F : ℍ → ℂ} (hF : ∀ γ ∈ Gamma0 N, ∀ τ, F (γ • τ) = F τ) (τ : ℍ)
    (i : Fin (N + 1)) : cosetVal hF τ (cosetOf N i) = orbitVal N F τ i := by
  refine Fin.cases ?_ (fun b ↦ ?_) i
  · simp [cosetOf, cosetVal_mk]
  · simp only [cosetOf, Fin.cons_succ, cosetVal_mk, inv_inv, orbitVal_succ, fricke_shift]

private theorem repMat_mul_inv_apply (a b : ℤ) :
    (repMat a * (repMat b)⁻¹).1 1 0 = b - a := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, coe_repMat,
    coe_repMat, Matrix.adjugate_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem repMat_apply_one_zero (b : ℤ) :
    (repMat b).1 1 0 = 1 := by
  rw [coe_repMat]
  simp

omit [NeZero N] in
theorem cosetOf_injective (hN : N.Prime) : Function.Injective (cosetOf N) := by
  intro i k hik
  induction i using Fin.cases with
  | zero =>
    induction k using Fin.cases with
    | zero => rfl
    | succ b =>
      exfalso
      simp only [cosetOf, Fin.cons_zero, Fin.cons_succ] at hik
      have h := QuotientGroup.eq.mp hik
      rw [inv_one, one_mul, Subgroup.inv_mem_iff, Gamma0_mem, repMat_apply_one_zero] at h
      have h1 : ((1 : ℤ) : ZMod N) = 0 := h
      rw [Int.cast_one] at h1
      have : Fact (1 < N) := ⟨hN.one_lt⟩
      exact one_ne_zero h1
  | succ a =>
    induction k using Fin.cases with
    | zero =>
      exfalso
      simp only [cosetOf, Fin.cons_zero, Fin.cons_succ] at hik
      have h := QuotientGroup.eq.mp hik
      rw [inv_inv, mul_one, Gamma0_mem, repMat_apply_one_zero] at h
      have h1 : ((1 : ℤ) : ZMod N) = 0 := h
      rw [Int.cast_one] at h1
      have : Fact (1 < N) := ⟨hN.one_lt⟩
      exact one_ne_zero h1
    | succ b =>
      simp only [cosetOf, Fin.cons_succ] at hik
      have h := QuotientGroup.eq.mp hik
      rw [inv_inv, Gamma0_mem, repMat_mul_inv_apply] at h
      have h1 : (((b : ℕ) : ℤ) : ZMod N) = (((a : ℕ) : ℤ) : ZMod N) := by
        have := sub_eq_zero.mp (by simpa using h)
        simpa using this
      have h2 : ((b : ℕ) : ZMod N) = ((a : ℕ) : ZMod N) := by simpa using h1
      have h3 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h2
      rw [Nat.mod_eq_of_lt b.isLt, Nat.mod_eq_of_lt a.isLt] at h3
      exact congrArg Fin.succ (Fin.ext h3.symm)

omit [NeZero N] in
theorem index_Gamma0_prime (hN : N.Prime) : (Gamma0 N).index = N + 1 := by
  rw [Gamma0_index_eq_prod_factorization hN.ne_zero, hN.factorization, Finsupp.prod,
    Finsupp.support_single N one_ne_zero, Finset.prod_singleton]
  simp

theorem cosetOf_bijective (hN : N.Prime) : Function.Bijective (cosetOf N) := by
  classical
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨cosetOf_injective hN, ?_⟩
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card,
    index_Gamma0_prime hN]

theorem trace_eq_sum_cosetVal (hN : N.Prime) {F : ℍ → ℂ}
    (hF : ∀ γ ∈ Gamma0 N, ∀ τ, F (γ • τ) = F τ) (τ : ℍ) :
    trace N F τ = ∑ q : SL(2, ℤ) ⧸ Gamma0 N, cosetVal hF τ q := by
  rw [trace, ← (cosetOf_bijective hN).sum_comp (cosetVal hF τ)]
  exact Finset.sum_congr rfl fun i _ ↦ (cosetVal_cosetOf hF τ i).symm

/-- **The trace is invariant under `SL₂(ℤ)`.** -/
theorem trace_smul (hN : N.Prime) {F : ℍ → ℂ}
    (hF : ∀ γ ∈ Gamma0 N, ∀ τ, F (γ • τ) = F τ) (γ : SL(2, ℤ)) (τ : ℍ) :
    trace N F (γ • τ) = trace N F τ := by
  rw [trace_eq_sum_cosetVal hN hF, trace_eq_sum_cosetVal hN hF]
  rw [← Equiv.sum_comp (MulAction.toPerm (γ⁻¹ : SL(2, ℤ)) : Equiv.Perm (SL(2, ℤ) ⧸ Gamma0 N))
    (cosetVal hF τ)]
  exact Finset.sum_congr rfl fun q _ ↦ cosetVal_smul hF τ γ q

end Invariance

/-! ## The class of functions -/

/-- The Laurent series over `ℂ` whose coefficients lie in the image of `R`. -/
def coeffSeries (R : Type*) [CommRing R] [Algebra R ℂ] : Subsemiring (LaurentSeries ℂ) :=
  (HahnSeries.mapRingHom (algebraMap R ℂ) : LaurentSeries R →+* LaurentSeries ℂ).rangeS

theorem mem_coeffSeries {R : Type*} [CommRing R] [Algebra R ℂ] {x : LaurentSeries ℂ} :
    x ∈ coeffSeries R ↔ ∀ n, x.coeff n ∈ (algebraMap R ℂ).rangeS :=
  HahnSeries.mem_map_rangeS

/-- **Functions on `X₀(N)` with poles only at the cusps and expansions over `R` at both cusps**:
holomorphic on `ℍ`, invariant under `Γ₀(N)`, and `F`, `F ∘ w_N` meromorphic at `i∞` with Laurent
`q`-coefficients in the image of `R`. -/
structure IsGamma0Fn (R : Type*) [CommRing R] [Algebra R ℂ] (F : ℍ → ℂ) : Prop where
  /-- `F` is holomorphic on the upper half-plane. -/
  mdiff : MDiff F
  /-- `F` is invariant under `Γ₀(N)`. -/
  inv : ∀ γ ∈ Gamma0 N, ∀ τ, F (γ • τ) = F τ
  /-- `F` is meromorphic at `i∞`. -/
  mer : MeromorphicAt (cuspFunction 1 F) 0
  /-- The Laurent `q`-coefficients of `F` lie in the image of `R`. -/
  coeff : TauCeti.UpperHalfPlane.laurentQExpansion 1 F ∈ coeffSeries R
  /-- `F ∘ w_N` is meromorphic at `i∞`. -/
  mer_fricke : MeromorphicAt (cuspFunction 1 (F ∘ fricke N)) 0
  /-- The Laurent `q`-coefficients of `F ∘ w_N` lie in the image of `R`. -/
  coeff_fricke : TauCeti.UpperHalfPlane.laurentQExpansion 1 (F ∘ fricke N) ∈ coeffSeries R

omit [NeZero N] in
theorem T_mem_Gamma0 : (ModularGroup.T : SL(2, ℤ)) ∈ Gamma0 N := by
  rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
  simp [ModularGroup.coe_T]

omit [NeZero N] in
theorem periodic_of_Gamma0_inv {F : ℍ → ℂ} (hinv : ∀ γ ∈ Gamma0 N, ∀ τ : ℍ, F (γ • τ) = F τ) :
    Function.Periodic (F ∘ ofComplex) 1 :=
  TauCeti.UpperHalfPlane.periodic_comp_ofComplex_iff.mpr fun τ ↦ by
    rw [← modular_T_smul]
    exact hinv ModularGroup.T (T_mem_Gamma0 N) τ

/-- The matrix `(1 0; −N 1)` of `Γ₀(N)`: the conjugate of `T` by the Fricke involution. -/
def lowerMat : SL(2, ℤ) := ⟨!![1, 0; -(N : ℤ), 1], by simp⟩

omit [NeZero N] in
theorem lowerMat_mem : lowerMat N ∈ Gamma0 N := by
  rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
  change (N : ℤ) ∣ -(N : ℤ)
  exact (dvd_refl _).neg_right

theorem fricke_vadd_one (τ : ℍ) : fricke N ((1 : ℝ) +ᵥ τ) = lowerMat N • fricke N τ := by
  apply UpperHalfPlane.ext
  rw [coe_fricke, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_specialLinearGroup_apply,
    coe_fricke]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hτ1 : (1 : ℂ) + (τ : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.one_im, zero_add, Complex.zero_im] at him
    exact τ.im_ne_zero him
  have h00 : (lowerMat N).1 0 0 = 1 := rfl
  have h01 : (lowerMat N).1 0 1 = 0 := rfl
  have h10 : (lowerMat N).1 1 0 = -(N : ℤ) := rfl
  have h11 : (lowerMat N).1 1 1 = 1 := rfl
  rw [h00, h01, h10, h11]
  push_cast
  field_simp
  ring

theorem periodic_fricke {F : ℍ → ℂ} (hinv : ∀ γ ∈ Gamma0 N, ∀ τ : ℍ, F (γ • τ) = F τ) :
    Function.Periodic ((F ∘ fricke N) ∘ ofComplex) 1 :=
  TauCeti.UpperHalfPlane.periodic_comp_ofComplex_iff.mpr fun τ ↦ by
    change F (fricke N ((1 : ℝ) +ᵥ τ)) = F (fricke N τ)
    rw [fricke_vadd_one, hinv _ (lowerMat_mem N)]

namespace IsGamma0Fn

variable {N} {R : Type*} [CommRing R] [Algebra R ℂ] {F G : ℍ → ℂ}

theorem periodic (hF : IsGamma0Fn N R F) : Function.Periodic (F ∘ ofComplex) 1 :=
  periodic_of_Gamma0_inv N hF.inv

theorem const (c : R) : IsGamma0Fn N R (fun _ ↦ algebraMap R ℂ c) where
  mdiff := mdifferentiable_const
  inv _ _ _ := rfl
  mer := TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const _
  coeff := by
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_const]
    exact ⟨HahnSeries.C c, by simp⟩
  mer_fricke := TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const _
  coeff_fricke := by
    change TauCeti.UpperHalfPlane.laurentQExpansion 1 (fun _ ↦ algebraMap R ℂ c) ∈ _
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_const]
    exact ⟨HahnSeries.C c, by simp⟩

theorem add (hF : IsGamma0Fn N R F) (hG : IsGamma0Fn N R G) : IsGamma0Fn N R (F + G) where
  mdiff := hF.mdiff.add hG.mdiff
  inv γ hγ τ := by simp only [Pi.add_apply, hF.inv γ hγ, hG.inv γ hγ]
  mer := TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_add hF.mer hG.mer
  coeff := by
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_add hF.mer hG.mer]
    exact add_mem hF.coeff hG.coeff
  mer_fricke := TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_add hF.mer_fricke hG.mer_fricke
  coeff_fricke := by
    change TauCeti.UpperHalfPlane.laurentQExpansion 1 (F ∘ fricke N + G ∘ fricke N) ∈ _
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_add hF.mer_fricke hG.mer_fricke]
    exact add_mem hF.coeff_fricke hG.coeff_fricke

theorem mul (hF : IsGamma0Fn N R F) (hG : IsGamma0Fn N R G) : IsGamma0Fn N R (F * G) where
  mdiff := hF.mdiff.mul hG.mdiff
  inv γ hγ τ := by simp only [Pi.mul_apply, hF.inv γ hγ, hG.inv γ hγ]
  mer := TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul hF.mer hG.mer
  coeff := by
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_mul hF.mer hG.mer]
    exact mul_mem hF.coeff hG.coeff
  mer_fricke := TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul hF.mer_fricke hG.mer_fricke
  coeff_fricke := by
    change TauCeti.UpperHalfPlane.laurentQExpansion 1 (F ∘ fricke N * G ∘ fricke N) ∈ _
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_mul hF.mer_fricke hG.mer_fricke]
    exact mul_mem hF.coeff_fricke hG.coeff_fricke

theorem one : IsGamma0Fn N R (1 : ℍ → ℂ) := by
  have h := const (N := N) (1 : R)
  rw [map_one] at h
  exact h

theorem pow (hF : IsGamma0Fn N R F) (n : ℕ) : IsGamma0Fn N R (F ^ n) := by
  induction n with
  | zero => simpa using one (N := N) (R := R)
  | succ n ih => rw [pow_succ]; exact ih.mul hF

end IsGamma0Fn

/-! ## The trace is a polynomial in `j` -/

section TracePolynomial

variable {N} {R : Type*} [CommRing R] [Algebra R ℂ] {F : ℍ → ℂ}

private theorem natCast_mem_rangeS (n : ℕ) : (n : ℂ) ∈ (algebraMap R ℂ).rangeS :=
  ⟨(n : R), map_natCast _ n⟩

private theorem qParam_shift_zpow (b : Fin N) (m : ℤ) :
    (𝕢 1 ((((b : ℤ) : ℝ) / ((N : ℤ) : ℝ) : ℝ) : ℂ)) ^ ((N : ℤ) * m) = 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [Function.Periodic.qParam, ← Complex.exp_intCast_mul]
  have h : (((N : ℤ) * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I *
      ((((b : ℤ) : ℝ) / ((N : ℤ) : ℝ) : ℝ) : ℂ) / (1 : ℝ)) =
      (((b : ℤ) * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

/-- **The trace of a function on `X₀(N)` with expansions over `R` is a polynomial in `j` over
`R`.** -/
theorem exists_aeval_j_eq_trace (hN : N.Prime) (hF : IsGamma0Fn N R F) :
    ∃ P : R[X], ∀ τ, aeval (j τ) P = trace N F τ := by
  have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN.pos
  set Fw : ℍ → ℂ := F ∘ fricke N with hFw
  set G : Fin N → ℍ → ℂ := fun b τ ↦ Fw (toGLReal hNpos.ne' (shiftMat N b) • τ) with hG
  have htr : trace N F = F + ∑ b : Fin N, G b := by
    funext τ
    rw [trace_eq, Pi.add_apply, Finset.sum_apply]
    rfl
  have hFwper : Function.Periodic (Fw ∘ ofComplex) 1 := periodic_fricke N hF.inv
  -- holomorphy
  have hmdiff : MDiff (trace N F) := by
    rw [htr]
    refine hF.mdiff.add (MDifferentiable.sum fun b _ ↦ ?_)
    exact (hF.mdiff.comp (mdifferentiable_fricke N)).comp (mdifferentiable_shift N b)
  -- periodicity
  have hper : Function.Periodic (trace N F ∘ ofComplex) 1 :=
    TauCeti.UpperHalfPlane.periodic_comp_ofComplex_iff.mpr fun τ ↦ by
      rw [← modular_T_smul, trace_smul hN hF.inv]
  -- meromorphy at period `N`
  let d : ℕ+ := ⟨N, hN.pos⟩
  have hcast : (((N : ℤ) : ℝ)) = ((d : ℕ) : ℝ) * 1 := by simp [d]
  have hF_N : MeromorphicAt (cuspFunction ((N : ℤ) : ℝ) F) 0 := by
    rw [hcast]
    exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pnat_mul one_pos hF.periodic hF.mer d
  have hG_N : ∀ b, MeromorphicAt (cuspFunction ((N : ℤ) : ℝ) (G b)) 0 := fun b ↦
    TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_comp_toGLReal_smul hNpos
      (shiftMat_mem_reps N b) hFwper hF.mer_fricke
  have hsum_mer : ∀ s : Finset (Fin N),
      MeromorphicAt (cuspFunction ((N : ℤ) : ℝ) (∑ b ∈ s, G b)) 0 ∧
        TauCeti.UpperHalfPlane.laurentQExpansion ((N : ℤ) : ℝ) (∑ b ∈ s, G b) =
          ∑ b ∈ s, TauCeti.UpperHalfPlane.laurentQExpansion ((N : ℤ) : ℝ) (G b) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const 0,
        TauCeti.UpperHalfPlane.laurentQExpansion_zero _⟩
    | insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb]
      refine ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_add (hG_N b) ih.1, ?_⟩
      rw [TauCeti.UpperHalfPlane.laurentQExpansion_add (hG_N b) ih.1, ih.2]
  have hmerN : MeromorphicAt (cuspFunction ((N : ℤ) : ℝ) (trace N F)) 0 := by
    rw [htr]
    exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_add hF_N (hsum_mer _).1
  have hmer1 : MeromorphicAt (cuspFunction 1 (trace N F)) 0 := by
    refine TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_of_pnat_mul one_pos hper hmdiff d ?_
    rw [← hcast]
    exact hmerN
  -- the Laurent expansion at period `N`, computed in two ways
  have hL1 : TauCeti.UpperHalfPlane.laurentQExpansion ((N : ℤ) : ℝ) (trace N F) =
      LaurentSeries.expand ℂ d (TauCeti.UpperHalfPlane.laurentQExpansion 1 (trace N F)) := by
    rw [hcast]
    exact TauCeti.UpperHalfPlane.laurentQExpansion_pnat_mul hper hmer1 d
  have hLF : TauCeti.UpperHalfPlane.laurentQExpansion ((N : ℤ) : ℝ) F =
      LaurentSeries.expand ℂ d (TauCeti.UpperHalfPlane.laurentQExpansion 1 F) := by
    rw [hcast]
    exact TauCeti.UpperHalfPlane.laurentQExpansion_pnat_mul hF.periodic hF.mer d
  have hLG : ∀ b : Fin N, ∀ m : ℤ,
      (TauCeti.UpperHalfPlane.laurentQExpansion ((N : ℤ) : ℝ) (G b)).coeff ((N : ℤ) * m) =
        (TauCeti.UpperHalfPlane.laurentQExpansion 1 Fw).coeff ((N : ℤ) * m) := by
    intro b m
    have h := TauCeti.UpperHalfPlane.laurentQExpansion_comp_toGLReal_smul hNpos
      (shiftMat_mem_reps N b) hFwper hF.mer_fricke
    have h1 : (((shiftMat N b).val 0 0).natAbs ^ 2).toPNat' = 1 := by
      apply Subtype.ext
      change ((1 : ℕ).toPNat' : ℕ) = 1
      exact PNat.toPNat'_coe one_pos
    rw [h1, LaurentSeries.expand_one, AlgHom.id_apply] at h
    change (TauCeti.UpperHalfPlane.laurentQExpansion ((N : ℤ) : ℝ)
      (fun τ ↦ Fw (toGLReal hNpos.ne' (shiftMat N b) • τ))).coeff ((N : ℤ) * m) = _
    rw [h, TauCeti.LaurentSeries.coeff_rescale, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    have hz := qParam_shift_zpow b m
    change (𝕢 1 ((((shiftMat N b).val 0 1 : ℝ) / ((shiftMat N b).val 1 1 : ℝ) : ℝ) : ℂ)) ^
      ((N : ℤ) * m) * _ = _
    have he : (((shiftMat N b).val 0 1 : ℝ) / ((shiftMat N b).val 1 1 : ℝ) : ℝ) =
        (((b : ℤ) : ℝ) / ((N : ℤ) : ℝ) : ℝ) := by
      simp [shiftMat]
    rw [he, hz, one_mul]
  have hcoeff : ∀ m : ℤ, (TauCeti.UpperHalfPlane.laurentQExpansion 1 (trace N F)).coeff m =
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 F).coeff m +
        (N : ℂ) * (TauCeti.UpperHalfPlane.laurentQExpansion 1 Fw).coeff ((N : ℤ) * m) := by
    intro m
    have h1 := congrArg (fun S : LaurentSeries ℂ ↦ S.coeff ((d : ℤ) * m)) hL1
    simp only [LaurentSeries.coeff_expand_mul] at h1
    rw [← h1]
    have h2 : TauCeti.UpperHalfPlane.laurentQExpansion ((N : ℤ) : ℝ) (trace N F) =
        TauCeti.UpperHalfPlane.laurentQExpansion ((N : ℤ) : ℝ) F +
          ∑ b : Fin N, TauCeti.UpperHalfPlane.laurentQExpansion ((N : ℤ) : ℝ) (G b) := by
      rw [htr, TauCeti.UpperHalfPlane.laurentQExpansion_add hF_N (hsum_mer _).1, (hsum_mer _).2]
    have hd : ((d : ℕ) : ℤ) = (N : ℤ) := rfl
    rw [h2, HahnSeries.coeff_add, hLF, LaurentSeries.coeff_expand_mul, HahnSeries.coeff_sum]
    congr 1
    rw [hd, Finset.sum_congr rfl fun b _ ↦ hLG b m, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  refine exists_aeval_j_eq (R := R) hmdiff (trace_smul hN hF.inv) hmer1 fun n _ ↦ ?_
  rw [hcoeff]
  exact add_mem (mem_coeffSeries.mp hF.coeff n)
    (mul_mem (natCast_mem_rangeS N) (mem_coeffSeries.mp hF.coeff_fricke _))

end TracePolynomial

end TauTrack.HeegnerBridge
